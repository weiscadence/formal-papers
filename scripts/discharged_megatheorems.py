#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Report `megatheorem`s that papers still assume but `PaperLib` has since discharged.

Standalone works in `formal-papers-<period>` pin a `PaperLib` revision and record the
`megatheorem`s they use in `formalization.yaml` `status.axioms`. When a later `PaperLib`
commit proves one of those results, nothing tells the paper: it keeps the axiom until someone
bumps its pin. This script makes that visible, statically (no Lean build):

- `--papers DIR...` reads every `formalization.yaml` under each directory (a period
  repository checkout or a single work package) and classifies each listed `PaperLib`
  `megatheorem` against the checked-out `PaperLib` (`--repo-root`, default this repository):
  `open` (still a `megatheorem`), `proved` (now an ordinary `theorem`/`lemma`), or `missing`
  (no declaration of that name, so it was renamed or pruned). Works whose every extra axiom is
  `proved` clear on a pin bump.
- `--since REF` lists `megatheorem`s declared at git revision `REF` (for example the tag
  works pin) that are no longer `megatheorem`s in the checkout, with the same classification.
  It reads `REF`'s `PaperLib/` blobs, so run it in a clone that has them (not a blobless one).
  Add `--only-since` to report just the `megatheorem`s gone since `REF` and the works that
  list them, which is what CI prints for a pull request (`--since HEAD^1`).

With `--papers`, the same scan is also read the other way: open `megatheorem`s ranked by how
many works they would free (works whose only remaining open `megatheorem` it is, counting
discharged ones as gone) and how many works list them at all. That is the list of what the
most papers are waiting on.

Usage:
  python3 scripts/discharged_megatheorems.py --papers ../formal-papers-2024 [--format markdown]
  python3 scripts/discharged_megatheorems.py --since v4.36.0 [--papers DIR...] [--format json]

The `markdown` format is meant for an issue body or a CI step summary. Exit status is 0 unless
`--fail-on-clearable` is given and at least one work clears on a bump.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import subprocess
import sys

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import formalization_yaml  # noqa: E402
import lean_source  # noqa: E402

STANDARD_LEAN_AXIOMS = frozenset(formalization_yaml.STANDARD_LEAN_AXIOMS)
SKIP_DIRS = frozenset({".git", ".lake", ".source", "node_modules", "__pycache__"})

_QUAL_NAME = lean_source._QUAL_NAME  # noqa: SLF001  (shared Lean identifier grammar)
_SCOPE_OR_THEOREM_RE = re.compile(
    r"^[ \t]*(?:"
    rf"namespace[ \t]+(?P<ns>{_QUAL_NAME})"
    rf"|(?P<sec_kw>(?:(?:public|private|noncomputable|meta)[ \t]+)*section)"
    rf"(?:[ \t]+(?P<sec>{_QUAL_NAME}))?(?=[ \t]*$)"
    r"|(?P<mutual>(?:(?:public|private|noncomputable|meta)[ \t]+)*mutual)(?=[ \t]*$)"
    rf"|(?P<end_kw>end)(?:[ \t]+(?P<end>{_QUAL_NAME}))?(?=[ \t]*$)"
    r"|(?:@\[[^\]\n]*\][ \t]*)*(?P<mods>(?:(?:public|protected|private|noncomputable)[ \t]+)*)"
    rf"(?P<kind>megatheorem|theorem|lemma)[ \t]+(?P<name>{_QUAL_NAME})"
    r")",
    re.MULTILINE,
)
_REQUIRE_BLOCK_RE = re.compile(r"(?ms)^\[\[require\]\]\s*\n(.*?)(?=^\[|\Z)")
_TOML_STR_RE = r'[ \t]*=[ \t]*"([^"\n]*)"'
_STATUS_BLOCK_RE = re.compile(r"(?ms)^status:[ \t]*\n(.*?)(?=^\S|\Z)")
_CANON_AXIOMS_RE = re.compile(r"(?m)^  axioms:(?: \[\])?[ \t]*\n((?:    - [^\n]+\n?)*)")


@dataclass(frozen=True)
class DeclSite:
  """Where a fully qualified `theorem`/`lemma`/`megatheorem` name is declared."""

  name: str
  kind: str
  rel_path: str
  line: int


@dataclass
class Paper:
  """One standalone work package and the `PaperLib` megatheorems it lists."""

  path: str
  pin: str
  axioms: list[str]
  status: dict[str, str] = field(default_factory=dict)

  @property
  def proved(self) -> list[str]:
    return [a for a in self.axioms if self.status.get(a) == "proved"]

  @property
  def missing(self) -> list[str]:
    return [a for a in self.axioms if self.status.get(a) == "missing"]

  @property
  def still_open(self) -> list[str]:
    return [a for a in self.axioms if self.status.get(a) == "open"]

  @property
  def verdict(self) -> str:
    if self.missing:
      return "stale"
    if self.proved and not self.still_open:
      return "clears"
    if self.proved:
      return "partial"
    return "open"


# --- Reading works ------------------------------------------------------------------------


def _iter_manifests(root: Path) -> Iterable[Path]:
  if root.is_file() and root.name == "formalization.yaml":
    yield root
    return
  for dirpath, dirnames, filenames in os.walk(root):
    dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
    if "formalization.yaml" in filenames:
      yield Path(dirpath) / "formalization.yaml"


def paperlib_pin(lakefile_text: str) -> str:
  """Returns the `rev` of the `[[require]]` entry named `PaperLib`, or `""`."""
  for block in _REQUIRE_BLOCK_RE.findall(lakefile_text):
    name = re.search(r"(?m)^name" + _TOML_STR_RE, block)
    if name and name.group(1) == "PaperLib":
      rev = re.search(r"(?m)^rev" + _TOML_STR_RE, block)
      return rev.group(1) if rev else ""
  return ""


def status_axioms(manifest: Path) -> list[str] | None:
  """Returns `status.axioms` from `manifest` (`[]` when absent, `None` when unreadable).

  Stamped manifests use the fixed Copybara layout (`  axioms:` then `    - <name>` lines), which
  is read directly; anything else falls back to the full `formalization_yaml` parser.
  """
  try:
    text = manifest.read_text(encoding="utf-8")
  except (OSError, UnicodeDecodeError) as exc:
    print(f"warning: skipping {manifest}: {exc}", file=sys.stderr)
    return None
  block = _STATUS_BLOCK_RE.search(text)
  if block is None:
    return []
  body = block.group(1)
  if not re.search(r"(?m)^[ \t]+axioms:", body):
    return []
  fast = _CANON_AXIOMS_RE.search(body)
  if fast is not None and (fast.group(1) or re.search(r"(?m)^  axioms: \[\][ \t]*$", body)):
    return [ln.strip()[2:].strip().strip("\"'") for ln in fast.group(1).splitlines() if ln.strip()]
  try:
    doc = formalization_yaml.load_formalization_yaml(text.encode("utf-8"))
  except (formalization_yaml.FormalizationYamlError, ValueError) as exc:
    print(f"warning: skipping {manifest}: {exc}", file=sys.stderr)
    return None
  status = doc.get("status")
  raw = status.get("axioms") if isinstance(status, Mapping) else None
  return [a for a in raw or () if isinstance(a, str)]


def read_paper(manifest: Path, base: Path) -> Paper | None:
  """Parses one work's `status.axioms` and `PaperLib` pin; `None` for hub/root manifests."""
  pkg = manifest.parent
  lakefile = pkg / "lakefile.toml"
  if not lakefile.is_file():
    return None
  pin = paperlib_pin(lakefile.read_text(encoding="utf-8", errors="replace"))
  if not pin:
    return None
  raw = status_axioms(manifest)
  if raw is None:
    return None
  axioms = [a for a in raw if a not in STANDARD_LEAN_AXIOMS]
  try:
    rel = pkg.resolve().relative_to(base.resolve()).as_posix()
  except ValueError:
    rel = pkg.as_posix()
  return Paper(path=f"{base.name}/{rel}" if rel != "." else base.name, pin=pin, axioms=axioms)


def read_papers(roots: Sequence[Path]) -> list[Paper]:
  papers: list[Paper] = []
  for root in roots:
    for manifest in _iter_manifests(root):
      if (paper := read_paper(manifest, root)) is not None:
        papers.append(paper)
  return papers


# --- Scanning PaperLib ----------------------------------------------------------------------


def scan_decls_in_text(text: str, wanted: frozenset[str] | None = None) -> list[tuple[str, str, int]]:
  """Returns `(fqn, kind, line)` for `theorem`/`lemma`/`megatheorem` declarations.

  Tracks `namespace`/`section`/`end` the same way as `lean_source.scan_megatheorems_in_text`.
  `private` declarations are skipped since a work cannot name them. When `wanted` is given,
  only declarations whose fully qualified name is in it are returned.
  """
  masked = lean_source.strip_comments_and_strings(text, mask_strings=False)
  scope: list[tuple[str, str]] = []
  out: list[tuple[str, str, int]] = []
  split = lean_source._split_clean_qual_name  # noqa: SLF001
  for m in _SCOPE_OR_THEOREM_RE.finditer(masked):
    if (ns := m.group("ns")) is not None:
      scope.extend(("ns", seg) for seg in split(ns))
    elif m.group("mutual") is not None:
      scope.append(("mutual", ""))
    elif m.group("end_kw") is not None:
      if not (end := m.group("end")):
        if scope:
          scope.pop()
      else:
        for seg in reversed(split(end)):
          for k in range(len(scope) - 1, -1, -1):
            if scope[k][1] == seg:
              del scope[k:]
              break
    elif m.group("sec_kw") is not None:
      segs = split(sec) if (sec := m.group("sec")) else [""]
      scope.extend(("sec", seg) for seg in segs)
    elif (raw := m.group("name")) is not None:
      if "private" in (m.group("mods") or "").split():
        continue
      segs = split(raw)
      fqn_segs = segs[1:] if segs and segs[0] == "_root_" else [s for k, s in scope if k == "ns" and s] + segs
      fqn = ".".join(fqn_segs)
      if fqn and (wanted is None or fqn in wanted):
        out.append((fqn, m.group("kind"), text.count("\n", 0, m.start()) + 1))
  return out


def _short_name_re(names: Iterable[str]) -> re.Pattern[bytes] | None:
  shorts = sorted({n.rsplit(".", 1)[-1] for n in names})
  if not shorts:
    return None
  alt = b"|".join(re.escape(s.encode()) for s in shorts)
  return re.compile(rb"(?<![A-Za-z0-9_'])(?:" + alt + rb")(?![A-Za-z0-9_'])")


def _rel_module(rel: str) -> str:
  return lean_source._clean_lean_name(lean_source.rel_path_to_module_name(rel))  # noqa: SLF001


def _walk_lean(pl_dir: Path) -> list[Path]:
  out: list[Path] = []
  for dirpath, dirnames, filenames in os.walk(pl_dir):
    dirnames[:] = sorted(d for d in dirnames if not (dirpath == str(pl_dir) and d == "Meta"))
    out.extend(Path(dirpath) / fn for fn in sorted(filenames) if fn.endswith(".lean"))
  return out


def _candidate_files(repo_root: Path, wanted: frozenset[str]) -> list[Path]:
  """`PaperLib/**/*.lean` files that mention `megatheorem` or a wanted short name.

  Uses `git grep` (fast, multi-threaded) when `repo_root` is a git worktree; otherwise every
  file is returned and the caller's own byte checks do the filtering.
  """
  pl_dir = repo_root / "PaperLib"
  needles = sorted({"megatheorem", *(n.rsplit(".", 1)[-1] for n in wanted)})
  proc = subprocess.run(
      ["git", "-C", str(repo_root), "grep", "-l", "-F", "--untracked", "-f", "-", "--", "PaperLib/*.lean"],
      input="\n".join(needles).encode(), capture_output=True, check=False,
  )
  if proc.returncode not in (0, 1):
    return _walk_lean(pl_dir)
  rels = sorted(set(proc.stdout.decode("utf-8", errors="replace").splitlines()))
  return [repo_root / r for r in rels if not r.startswith("PaperLib/Meta/")]


def scan_worktree(repo_root: Path, wanted: Iterable[str]) -> tuple[dict[str, str], dict[str, DeclSite]]:
  """Single pass over `PaperLib/**/*.lean`.

  Returns every live `megatheorem` mapped to its `path:line`, and the declaration site of every
  name in `wanted`.
  """
  wanted_set = frozenset(wanted)
  short_re = _short_name_re(wanted_set)
  live: dict[str, str] = {}
  sites: dict[str, DeclSite] = {}
  pl_dir = repo_root / "PaperLib"
  if not pl_dir.is_dir():
    raise SystemExit(f"error: no PaperLib/ directory under {repo_root}")
  for fpath in _candidate_files(repo_root, wanted_set):
    raw = fpath.read_bytes()
    has_mega = b"megatheorem" in raw
    has_wanted = bool(short_re and short_re.search(raw))
    if not (has_mega or has_wanted):
      continue
    rel = fpath.relative_to(repo_root).as_posix()
    text = raw.decode("utf-8", errors="replace")
    if has_mega:
      for d in lean_source.scan_megatheorems_in_text(_rel_module(rel), text, rel_path=rel):
        live.setdefault(d.theorem, f"{rel}:{d.line}")
    if has_wanted:
      for fqn, kind, line in scan_decls_in_text(text, wanted_set):
        if kind != "megatheorem" or fqn not in sites:
          sites.setdefault(fqn, DeclSite(fqn, kind, rel, line))
  return live, sites


def _git(repo: Path, *args: str, stdin: bytes | None = None) -> bytes:
  proc = subprocess.run(["git", "-C", str(repo), *args], input=stdin, capture_output=True, check=False)
  if proc.returncode not in (0, 1):  # `git grep` exits 1 when nothing matches
    raise SystemExit(f"error: git {' '.join(args[:3])} failed: {proc.stderr.decode(errors='replace')[:300]}")
  return proc.stdout


def megatheorems_at_rev(repo_root: Path, rev: str) -> dict[str, str]:
  """Maps each `megatheorem` declared at git `rev` to its `PaperLib/` path at that revision."""
  if subprocess.run(["git", "-C", str(repo_root), "rev-parse", "--verify", "-q", f"{rev}^{{commit}}"],
                    capture_output=True, check=False).returncode:
    raise SystemExit(f"error: unknown revision {rev!r} in {repo_root} (try `git fetch --tags`)")
  if _git(repo_root, "config", "--get-regexp", r"^remote\..*\.promisor$").strip():
    print(f"note: {repo_root} is a partial clone; reading {rev}'s PaperLib/ blobs may fetch them one by one "
          "(a clone with blobs, or `git fetch --refetch`, is much faster)", file=sys.stderr)
  paths = [
      p for p in _git(repo_root, "grep", "-l", "-I", "-F", "megatheorem", rev, "--", "PaperLib/").decode().splitlines()
      if p.endswith(".lean")
  ]
  out: dict[str, str] = {}
  if not paths:
    return out
  rels = [p.split(":", 1)[1] if p.startswith(f"{rev}:") else p for p in paths]
  rels = [r for r in rels if not r.startswith("PaperLib/Meta/")]
  blob = _git(repo_root, "cat-file", "--batch", stdin="".join(f"{rev}:{r}\n" for r in rels).encode())
  pos = 0
  for rel in rels:
    nl = blob.index(b"\n", pos)
    header = blob[pos:nl].split()
    if len(header) < 3 or header[1] != b"blob":
      pos = nl + 1
      continue
    size = int(header[2])
    text = blob[nl + 1 : nl + 1 + size].decode("utf-8", errors="replace")
    pos = nl + 1 + size + 1
    for d in lean_source.scan_megatheorems_in_text(_rel_module(rel), text, rel_path=rel):
      out.setdefault(d.theorem, rel)
  return out


def classify(name: str, live: Mapping[str, str], sites: Mapping[str, DeclSite]) -> str:
  if name in live:
    return "open"
  return "proved" if name in sites else "missing"


# --- Report -----------------------------------------------------------------------------------


def build_report(
    repo_root: Path,
    papers: Sequence[Paper] | None,
    since: str | None,
    *,
    all_open: bool = False,
    only_since: bool = False,
) -> dict[str, object]:
  listed = {a for p in papers or () for a in p.axioms}
  at_rev = megatheorems_at_rev(repo_root, since) if since else {}
  live, sites = scan_worktree(repo_root, listed | set(at_rev))
  status = {n: classify(n, live, sites) for n in listed | set(at_rev)}
  for p in papers or ():
    p.status = {a: status[a] for a in p.axioms}

  listing: dict[str, list[str]] = defaultdict(list)
  for p in papers or ():
    for a in p.axioms:
      listing[a].append(p.path)

  def site(n: str) -> str:
    return f"{sites[n].rel_path}:{sites[n].line}" if n in sites else ""

  changed = sorted((n for n, s in status.items() if s != "open"), key=lambda n: (status[n] != "proved", n))
  if only_since:
    # Keep only what changed between `since` and HEAD, for a per-PR summary.
    changed = [n for n in changed if n in at_rev]
  head = _git(repo_root, "rev-parse", "HEAD").decode().strip() if (repo_root / ".git").exists() else ""
  report: dict[str, object] = {
      "head": head,
      "since": since or "",
      "only_since": only_since,
      "live_megatheorems": len(live),
      "discharged": [
          {
              "name": n,
              "status": status[n],
              "declared_at": site(n),
              "was_at": at_rev.get(n, ""),
              "papers": sorted(listing.get(n, ())),
          }
          for n in changed
          if n in at_rev or listing.get(n)
      ],
  }
  if papers is not None:
    gone = set(changed)
    by_verdict: dict[str, list[Paper]] = defaultdict(list)
    for p in papers:
      if not only_since or gone.intersection(p.axioms):
        by_verdict[p.verdict].append(p)
    report["papers_scanned"] = len(papers)
    report["papers_with_megatheorems"] = sum(1 for p in papers if p.axioms)
    report["pins"] = dict(sorted(_count(p.pin for p in papers).items()))
    for verdict in ("clears", "partial", "stale"):
      report[verdict] = [
          {"path": p.path, "pin": p.pin, "proved": p.proved, "open": p.still_open, "missing": p.missing}
          for p in sorted(by_verdict.get(verdict, ()), key=lambda q: q.path)
      ]
    if only_since:
      return report
    # Demand: the same join read the other way, for megatheorems that are still open.
    freed: dict[str, int] = defaultdict(int)
    for p in papers:
      if len(p.still_open) == 1 and not p.missing:
        freed[p.still_open[0]] += 1
    report["demand"] = sorted(
        (
            {"name": m, "declared_at": live[m], "works_freed": freed.get(m, 0),
             "works_listing": len(listing.get(m, ())), "papers": sorted(listing.get(m, ()))}
            for m in live
            if all_open or listing.get(m)
        ),
        key=lambda r: (-r["works_freed"], -r["works_listing"], r["name"]),
    )
    report["open_unlisted"] = sum(1 for m in live if not listing.get(m))
  return report


def _count(items: Iterable[str]) -> dict[str, int]:
  out: dict[str, int] = defaultdict(int)
  for it in items:
    out[it] += 1
  return out


def format_text(report: Mapping[str, object]) -> str:
  lines = [f"PaperLib HEAD {str(report['head'])[:12] or '(worktree)'}: {report['live_megatheorems']} live megatheorems"]
  if report.get("since"):
    lines.append(f"Compared with megatheorems at {report['since']}.")
  disc = list(report["discharged"])  # type: ignore[arg-type]
  lines.append(f"{len(disc)} no longer megatheorems:")
  for d in disc:
    where = d["declared_at"] or "no declaration at HEAD"
    tail = f"  papers: {len(d['papers'])}" if "papers_scanned" in report else ""
    lines.append(f"  {d['status']:<8} {d['name']}  [{where}]{tail}")
  if "papers_scanned" in report:
    lines.append(
        f"{report['papers_scanned']} works scanned, {report['papers_with_megatheorems']} list a megatheorem; "
        f"pins: {', '.join(f'{k} x{v}' for k, v in report['pins'].items())}"  # type: ignore[union-attr]
    )
    for verdict, label in (
        ("clears", "clear on a pin bump"),
        ("partial", "lose some axioms on a bump"),
        ("stale", "list a name HEAD no longer declares (check for a rename before bumping)"),
    ):
      rows = list(report[verdict])  # type: ignore[arg-type]
      lines.append(f"{len(rows)} works {label}:")
      lines += [f"  {r['path']} (pin {r['pin']}): proved {', '.join(r['proved']) or '-'}"
                + (f"; still open {', '.join(r['open'])}" if r["open"] else "")
                + (f"; missing {', '.join(r['missing'])}" if r["missing"] else "") for r in rows]
    demand = list(report.get("demand", ()))  # type: ignore[arg-type]
    top = int(report.get("top", 25))  # type: ignore[arg-type]
    lines.append(f"Most-needed open megatheorems ({len(demand)} listed by a work; "
                 f"{report.get('open_unlisted', 0)} listed by none), by works freed then works listing:")
    lines += [f"  freed {r['works_freed']:>3}  listing {r['works_listing']:>3}  {r['name']}  [{r['declared_at']}]"
              for r in demand[:top]]
    if len(demand) > top:
      lines.append(f"  ... {len(demand) - top} more (--top N, or --format json for all)")
  return "\n".join(lines) + "\n"


def format_markdown(report: Mapping[str, object]) -> str:
  head = str(report["head"])[:12] or "worktree"
  out = [f"### Discharged megatheorems (PaperLib `{head}`)", ""]
  if report.get("only_since"):
    out = [f"### Megatheorems discharged since `{report['since']}` (PaperLib `{head}`)", ""]
  elif report.get("since"):
    out += [f"Compared with `{report['since']}`.", ""]
  disc = list(report["discharged"])  # type: ignore[arg-type]
  if disc:
    with_papers = "papers_scanned" in report
    out += ["| Megatheorem | Now | Declared at |" + (" Works listing it |" if with_papers else ""),
            "|---|---|---|" + ("---|" if with_papers else "")]
    for d in disc:
      where = f"`{d['declared_at']}`" if d["declared_at"] else "-"
      out.append(f"| `{d['name']}` | {d['status']} | {where} |" + (f" {len(d['papers'])} |" if with_papers else ""))
  elif report.get("only_since"):
    out.append("No megatheorem was discharged or removed.")
  else:
    out.append("No listed megatheorem has been discharged.")
  if "papers_scanned" in report:
    out += ["", f"{report['papers_scanned']} works scanned; {report['papers_with_megatheorems']} list a megatheorem."]
    for verdict, label in (
        ("clears", "Works that clear on a pin bump"),
        ("partial", "Works that lose some axioms on a bump"),
        ("stale", "Works listing a name HEAD no longer declares"),
    ):
      rows = list(report[verdict])  # type: ignore[arg-type]
      if not rows:
        continue
      out += ["", f"**{label} ({len(rows)})**", ""]
      for r in rows:
        extra = (f"; still open: {', '.join('`' + a + '`' for a in r['open'])}" if r["open"] else "") + (
            f"; missing: {', '.join('`' + a + '`' for a in r['missing'])}" if r["missing"] else "")
        out.append(f"- `{r['path']}` (pin `{r['pin']}`): proved {', '.join('`' + a + '`' for a in r['proved']) or '-'}"
                   f"{extra}")
    demand = list(report.get("demand", ()))  # type: ignore[arg-type]
    top = int(report.get("top", 25))  # type: ignore[arg-type]
    if demand:
      out += ["", f"**Most-needed open megatheorems** ({len(demand)} listed by a work, "
              f"{report.get('open_unlisted', 0)} by none; top {min(top, len(demand))})", "",
              "| Megatheorem | Works freed | Works listing | Declared at |", "|---|---|---|---|"]
      out += [f"| `{r['name']}` | {r['works_freed']} | {r['works_listing']} | `{r['declared_at']}` |"
              for r in demand[:top]]
  return "\n".join(out) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
  ap.add_argument("--repo-root", type=Path, default=SCRIPTS_DIR.parent,
                  help="formal-papers checkout whose PaperLib/ is the target (default: this repository)")
  ap.add_argument("--papers", type=Path, nargs="+", metavar="DIR",
                  help="period repository checkouts or work package directories to scan")
  ap.add_argument("--since", metavar="REF", help="also list megatheorems at git REF that HEAD no longer has")
  ap.add_argument("--format", choices=("text", "markdown", "json"), default="text")
  ap.add_argument("--top", type=int, default=25, metavar="N",
                  help="rows of the most-needed list in text and markdown output (default 25)")
  ap.add_argument("--all-open", action="store_true",
                  help="include open megatheorems that no scanned work lists in the demand list")
  ap.add_argument("--only-since", action="store_true",
                  help="with --since: report only megatheorems gone since REF and the works that list them")
  ap.add_argument("--fail-on-clearable", action="store_true",
                  help="exit 1 when at least one scanned work clears on a pin bump")
  args = ap.parse_args(argv)
  if not args.papers and not args.since:
    ap.error("give --papers DIR..., --since REF, or both")
  if args.only_since and not args.since:
    ap.error("--only-since needs --since REF")
  for p in args.papers or ():
    if not p.exists():
      ap.error(f"--papers path does not exist: {p}")
  papers = read_papers(args.papers) if args.papers else None
  report = build_report(
      args.repo_root.resolve(), papers, args.since, all_open=args.all_open, only_since=args.only_since
  )
  if args.format != "json":
    report["top"] = args.top
  if args.format == "json":
    sys.stdout.write(json.dumps(report, indent=1, sort_keys=False) + "\n")
  elif args.format == "markdown":
    sys.stdout.write(format_markdown(report))
  else:
    sys.stdout.write(format_text(report))
  return 1 if args.fail_on_clearable and report.get("clears") else 0


if __name__ == "__main__":
  sys.exit(main())
