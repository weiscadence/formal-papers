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

"""Static dependency report for PaperLib megatheorems.

Scans Lean sources (no build, no Lean toolchain needed) and reports:

1. every declaration made with the `megatheorem` command (each one is backed by a
   private `<name>.megatheoremAx` kernel axiom, see PaperLib/Meta/Megatheorem.lean);
2. which `@[megatheorem_corollary]` declarations, files and packages refer to each
   megatheorem, directly or through other tagged corollaries, ranked by the number
   of dependent packages ("most impactful to discharge");
3. lint findings for `@[megatheorem_corollary]` tags that look stale.

Lint rules:

* `no-megatheorem-in-import-cone` (error): the tagged declaration lives in a file
  whose transitive import closure contains no `megatheorem` declaration at all, so
  it cannot depend on one.  Sound up to import parsing.
* `no-megatheorem-reference` (warning): the body of the tagged declaration names
  no megatheorem and no tagged corollary that reaches one.  Heuristic: the
  `forbidExtraAxioms` linter keeps untagged PaperLib declarations away from
  megatheorem axioms, so a real dependency passes through a tagged name, but
  one brought in by instance resolution, a `simp`/`grind` set, notation or
  other elaboration is invisible to a text scan.  Confirm with
  `#print axioms` before removing a tag.

Everything here is a textual approximation of what the kernel knows.  Names are
resolved by dotted-suffix matching, not by elaboration.  `#print axioms` and the
PaperLib axiom audit remain the source of truth.

Usage:
  python3 scripts/megatheorem_report.py                 # markdown to stdout
  python3 scripts/megatheorem_report.py --json          # machine readable
  python3 scripts/megatheorem_report.py --check         # exit 1 on lint errors
  python3 scripts/megatheorem_report.py --check --strict  # warnings fail too
  python3 scripts/megatheorem_report.py --check --lint-only  # skip the ranking
  python3 scripts/megatheorem_report.py --check --files A.lean B.lean
  python3 scripts/megatheorem_report.py --check --changed origin/main

`--files` and `--changed` read only the import cones of the named files and
report the findings a full run gives for them.  After discharging a
megatheorem use a whole-tree run: the stale tags are in files that import it.
"""

from __future__ import annotations

import argparse
import bisect
import dataclasses
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SOURCE_DIRS = ("PaperLib",)
SKIP_PREFIXES = ("PaperLib/Meta/",)
COROLLARY_ATTR = "megatheorem_corollary"

# Imports are read from the text ahead of the module docstring, or from this
# many leading characters when a file has none.
HEAD_CHARS = 20000

RULE_CONE = "no-megatheorem-in-import-cone"
RULE_REF = "no-megatheorem-reference"

_MODIFIERS = r"(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)"
_KEYWORDS = (
    r"(?:megatheorem|theorem|lemma|def|abbrev|instance|structure|class|inductive|"
    r"opaque|axiom|example)"
)
DECL_RE = re.compile(
    r"^[ \t]*(?P<attrs>(?:@\[[^\]]*\][ \t\r\n]*)*)"
    r"(?P<mods>(?:" + _MODIFIERS + r"[ \t\r\n]+)*)"
    r"(?P<kw>" + _KEYWORDS + r")\b"
    r"(?:[ \t]*\(priority[^)]*\))?"
    r"[ \t]*(?P<name>[^\s(){}\[\]:⦃⦄]*)",
    re.MULTILINE,
)
SCOPE_RE = re.compile(
    r"^[ \t]*(?:(?:public|private|noncomputable|meta)[ \t]+)*"
    r"(?P<kw>namespace|section|end)\b[ \t]*(?P<name>[^\s]*)",
    re.MULTILINE,
)
ATTR_CMD_RE = re.compile(
    r"^[ \t]*(?:local[ \t]+|scoped[ \t]+)?attribute[ \t]*\[(?P<attrs>[^\]]*)\](?P<names>[^\n]*)",
    re.MULTILINE,
)
IMPORT_RE = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(?P<mod>[^\s]+)",
    re.MULTILINE,
)
OPEN_RE = re.compile(r"^[ \t]*open[ \t]+(?P<names>[^\n]*)", re.MULTILINE)
IDENT_RE = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")
# An identifier with the dot of `x |>.foo`, `(f x).foo` or `.foo` kept, which marks a projection.
REF_RE = re.compile(r"\.?" + IDENT_RE.pattern)
WORD_RE = re.compile(r"[^\W\d][\w'!?]*")
ATTR_NAME_RE = re.compile(r"(?<![\w.])" + COROLLARY_ATTR + r"(?![\w])")


@dataclasses.dataclass
class Decl:
    name: str  # fully qualified best-effort name ('' for anonymous instances)
    kind: str  # megatheorem / theorem / lemma / instance / ...
    file: str  # repo-relative posix path
    line: int
    tagged: bool = False  # carries @[megatheorem_corollary]
    refs_mega: set[str] = dataclasses.field(default_factory=set)
    refs_cor: set[str] = dataclasses.field(default_factory=set)

    @property
    def key(self) -> str:
        return self.name or f"<anonymous {self.kind} {self.file}:{self.line}>"


_OUTER_TOKEN_RE = re.compile(r"""/-|--[^\n]*|'"'|"(?:\\.|[^"\\])*\"?""", re.DOTALL)
_BLOCK_TOKEN_RE = re.compile(r"/-|-/")
_NON_NEWLINE_RE = re.compile(r"[^\n]")


def _blank(segment: str) -> str:
    return _NON_NEWLINE_RE.sub(" ", segment)


def strip_comments(text: str) -> str:
    """Blank out comments and string literals, preserving newlines and offsets."""
    out: list[str] = []
    pos, n = 0, len(text)
    while pos < n:
        m = _OUTER_TOKEN_RE.search(text, pos)
        if m is None:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        tok = m.group()
        if tok == "'\"'":
            out.append(tok)
            pos = m.end()
        elif tok != "/-":
            out.append(_blank(tok))
            pos = m.end()
        else:
            depth, cur = 1, m.end()
            while depth and cur < n:
                b = _BLOCK_TOKEN_RE.search(text, cur)
                if b is None:
                    cur = n
                    break
                depth += 1 if b.group() == "/-" else -1
                cur = b.end()
            out.append(_blank(text[m.start() : cur]))
            pos = cur
    return "".join(out)


def package_of(rel: str) -> str:
    """Package = the first three path components, e.g. PaperLib/Area/Package."""
    parts = rel.split("/")
    if len(parts) >= 4:
        return "/".join(parts[:3])
    return rel[:-5] if rel.endswith(".lean") else rel


def module_to_rel(mod: str) -> str:
    return mod.replace(".", "/") + ".lean"


def _clean_name(raw: str) -> str:
    name = raw.strip()
    # The name pattern stops at '{', so 'foo.{u}' arrives here as 'foo.'.
    name = re.sub(r"\.\{[^}]*\}?$", "", name).rstrip(".")
    return name.strip("«»")


def parse_decls(rel: str, stripped: str) -> list[tuple[Decl, int, int]]:
    """Return (decl, start, end) for every declaration in comment-stripped text."""
    events: list[tuple[int, str, re.Match[str]]] = []
    for m in DECL_RE.finditer(stripped):
        events.append((m.start(), "decl", m))
    for m in SCOPE_RE.finditer(stripped):
        events.append((m.start(), "scope", m))
    events.sort(key=lambda e: e[0])

    stack: list[tuple[str, str]] = []
    found: list[tuple[Decl, int]] = []
    for pos, kind, m in events:
        if kind == "scope":
            kw, name = m.group("kw"), m.group("name")
            if kw == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((kw, name))
            continue
        raw = _clean_name(m.group("name"))
        kw = m.group("kw")
        if kw == "example":
            raw = ""
        ns = ".".join(n for k, n in stack if k == "namespace" and n)
        if raw.startswith("_root_."):
            full = raw[len("_root_.") :]
        elif raw:
            full = f"{ns}.{raw}" if ns else raw
        else:
            full = ""
        line = stripped.count("\n", 0, m.start("kw")) + 1
        tagged = bool(ATTR_NAME_RE.search(m.group("attrs") or ""))
        found.append((Decl(full, kw, rel, line, tagged), pos))

    result = []
    for idx, (decl, pos) in enumerate(found):
        end = found[idx + 1][1] if idx + 1 < len(found) else len(stripped)
        result.append((decl, pos, end))

    # attribute [megatheorem_corollary] foo bar
    by_name = {d.name: d for d, _, _ in result if d.name}
    for m in ATTR_CMD_RE.finditer(stripped):
        if not ATTR_NAME_RE.search(m.group("attrs")):
            continue
        for tok in IDENT_RE.findall(m.group("names")):
            for full, decl in by_name.items():
                if full == tok or full.endswith("." + tok):
                    decl.tagged = True
    return result


class NameIndex:
    """Resolve identifier tokens to known declarations by dotted suffix."""

    def __init__(self) -> None:
        self._by_last: dict[str, list[tuple[str, str]]] = {}
        self.ambiguous = 0

    def add(self, full: str, file: str) -> None:
        self._by_last.setdefault(full.rsplit(".", 1)[-1], []).append((full, file))

    def lasts(self) -> set[str]:
        return set(self._by_last)

    def resolve(
        self,
        token: str,
        file: str,
        visible: set[str] | None = None,
        scopes: frozenset[str] | None = None,
    ) -> set[str]:
        """Return the known names that ``token``, read in ``file``, may refer to.

        ``visible`` is the set of files whose declarations can be seen from
        ``file`` (itself and its import cone); ``scopes`` holds the namespaces
        that are entered or opened there.  A token with a leading dot is a
        projection, for which the scopes are not consulted.
        """
        if token.startswith("."):
            # A projection off an arbitrary term: only its type picks the namespace.
            token, scopes = token[1:], None
        parts = token.split(".")
        found: set[str] = set()
        # Every dotted prefix may be the constant and the rest a projection:
        # `foo.bar h` can be `Ns.foo.bar` or `Ns.foo` followed by `.bar`.  Each
        # prefix is matched on its longest dotted suffix.
        for end in range(len(parts), 0, -1):
            cands = self._by_last.get(parts[end - 1])
            if not cands:
                continue
            if visible is not None:
                cands = [c for c in cands if c[1] in visible]
            for start in range(0, end):
                suffix = ".".join(parts[start:end])
                dotted = "." + suffix
                hits = [c for c in cands if c[0] == suffix or c[0].endswith(dotted)]
                if not hits:
                    continue
                if len(hits) > 1:
                    # With dot notation (start > 0) the receiver's type picks the
                    # namespace, so the enclosing namespaces say nothing.
                    hits = self._narrow(hits, len(suffix), file, scopes if start == 0 else None)
                found.update(c[0] for c in hits)
                break
        return found

    def _narrow(
        self,
        hits: list[tuple[str, str]],
        suffix_len: int,
        file: str,
        scopes: frozenset[str] | None,
    ) -> list[tuple[str, str]]:
        """Prefer names in an entered/opened namespace, then same file, then package."""
        package = package_of(file)
        for keep in (
            lambda c: scopes is not None and c[0][: len(c[0]) - suffix_len].rstrip(".") in scopes,
            lambda c: c[1] == file,
            lambda c: package_of(c[1]) == package,
        ):
            kept = [c for c in hits if keep(c)]
            if kept:
                hits = kept
            if len(hits) == 1:
                return hits
        self.ambiguous += 1
        return hits


def scope_table(stripped: str) -> list[tuple[int, frozenset[str]]]:
    """Offsets at which the namespaces a short name may omit change.

    Each entry gives the prefixes in force from that offset on: the enclosing
    namespaces, everything opened in an enclosing scope, and their nestings.
    `open X in` lasts until the next scope command.
    """
    events = [(m.start(), m, None) for m in SCOPE_RE.finditer(stripped)]
    events += [(m.start(), None, m) for m in OPEN_RE.finditer(stripped)]
    events.sort(key=lambda e: e[0])
    frames: list[tuple[str, set[str]]] = [("", set())]
    table = [(0, frozenset({""}))]
    for pos, scope, opening in events:
        once: set[str] = set()
        if scope is not None:
            if scope.group("kw") == "end":
                if len(frames) > 1:
                    frames.pop()
            else:
                name = scope.group("name") if scope.group("kw") == "namespace" else ""
                frames.append((name, set()))
        else:
            names, target = set(), frames[-1][1]
            for word in opening.group("names").split():
                if word == "scoped":
                    continue
                if word == "in":
                    target = once
                if word in ("in", "hiding", "renaming") or not IDENT_RE.fullmatch(word):
                    break
                names.add(word)
            target.update(names)
        parts = [p for name, _ in frames for p in name.split(".") if p and p != "_root_"]
        entered = {".".join(parts[:i]) for i in range(1, len(parts) + 1)}
        opened = once.union(*(opens for _, opens in frames))
        nested = {f"{ns}.{name}" for ns in entered for name in opened}
        table.append((pos, frozenset({""} | entered | opened | nested)))
    return table


def scopes_at(table: list[tuple[int, frozenset[str]]], pos: int) -> frozenset[str]:
    """Scopes in force at offset ``pos`` of the text ``table`` was built from."""
    return table[bisect.bisect_right([start for start, _ in table], pos) - 1][1]


def all_scopes(table: list[tuple[int, frozenset[str]]]) -> frozenset[str]:
    """Every scope in force anywhere in the file."""
    return frozenset().union(*(scopes for _, scopes in table))


def iter_lean_files(root: Path, source_dirs: tuple[str, ...]) -> list[str]:
    rels: list[str] = []
    for src in source_dirs:
        base = root / src
        if base.is_file():
            rels.append(src)
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = sorted(d for d in dirnames if d not in (".lake", ".git"))
            for fn in sorted(filenames):
                if fn.endswith(".lean"):
                    rels.append((Path(dirpath) / fn).relative_to(root).as_posix())
    return [r for r in rels if not r.startswith(SKIP_PREFIXES)]


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace")


def read_source(path: Path) -> tuple[str, str | None]:
    """Return ``(import head, text)``; text is None without a megatheorem token.

    Most files never mention a megatheorem, so the token is searched for in the
    raw bytes and only the import head of those files is decoded.
    """
    data = path.read_bytes()
    cut = data.find(b"\n/-!")
    if b"megatheorem" in data or b"\r" in data:
        text = data.decode("utf-8", errors="replace")
        text = text.replace("\r\n", "\n").replace("\r", "\n")
        cut = text.find("\n/-!")
        head = text[:cut] if cut >= 0 else text[:HEAD_CHARS]
        return head, (text if "megatheorem" in text else None)
    if cut >= 0:
        return data[:cut].decode("utf-8", errors="replace"), None
    return data[: 4 * HEAD_CHARS].decode("utf-8", errors="replace")[:HEAD_CHARS], None


def in_tree(root: Path, source_dirs: tuple[str, ...], rel: str) -> bool:
    """Whether ``rel`` is one of the files ``iter_lean_files`` would list."""
    if not rel.endswith(".lean") or rel.startswith(SKIP_PREFIXES):
        return False
    if any(part in (".lake", ".git") for part in rel.split("/")[:-1]):
        return False
    if not any(rel == src or rel.startswith(src.rstrip("/") + "/") for src in source_dirs):
        return False
    return (root / rel).is_file()


def analyze(
    root: Path,
    source_dirs: tuple[str, ...] = DEFAULT_SOURCE_DIRS,
    only: list[str] | None = None,
    lint_only: bool = False,
) -> dict:
    """Scan the tree and return the report.

    With ``only`` (repo-relative paths) just those files are linted and nothing
    but their import cones is read; the findings are the ones a full run
    reports for the same files.  ``lint_only`` lints the whole tree but skips
    the file-level dependency pass.
    """
    imports: dict[str, list[str]] = {}
    blocks: dict[str, list[tuple[Decl, int, int]]] = {}
    stripped_cache: dict[str, str] = {}

    def scan(rel: str, known) -> None:
        # Imports for every file; declarations for files mentioning megatheorems.
        head, text = read_source(root / rel)
        imports[rel] = [
            p for p in (module_to_rel(m.group("mod")) for m in IMPORT_RE.finditer(head)) if known(p)
        ]
        if text is not None:
            stripped = strip_comments(text)
            if "megatheorem" in stripped:
                stripped_cache[rel] = stripped
                blocks[rel] = parse_decls(rel, stripped)

    targets: set[str] | None = None
    if only is None:
        files = iter_lean_files(root, source_dirs)
        file_set = set(files)
        for rel in files:
            scan(rel, file_set.__contains__)
    else:
        known_memo: dict[str, bool] = {}

        def known(rel: str) -> bool:
            if rel not in known_memo:
                known_memo[rel] = in_tree(root, source_dirs, rel)
            return known_memo[rel]

        targets = {rel for rel in only if known(rel)}
        seen, todo = set(targets), sorted(targets)
        while todo:
            rel = todo.pop()
            scan(rel, known)
            for nxt in imports[rel]:
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        files = sorted(seen)

    megas: dict[str, Decl] = {}
    cors: dict[str, Decl] = {}
    mega_index, cor_index = NameIndex(), NameIndex()
    for rel, items in blocks.items():
        for decl, _, _ in items:
            if decl.kind == "megatheorem" and decl.name:
                megas[decl.name] = decl
                mega_index.add(decl.name, rel)
            elif decl.tagged:
                cors[decl.key] = decl
                if decl.name:
                    cor_index.add(decl.name, rel)

    # A name only counts as a reference when its declaring file is the current
    # file or one of its transitive imports; this removes most accidental
    # suffix matches (dot notation such as h.symm, reused short names).
    cone_cache: dict[str, set[str]] = {}

    def cone(rel: str) -> set[str]:
        if rel not in cone_cache:
            cone_cache.clear()
            seen, todo = {rel}, [rel]
            while todo:
                for nxt in imports.get(todo.pop(), ()):
                    if nxt not in seen:
                        seen.add(nxt)
                        todo.append(nxt)
            cone_cache[rel] = seen
        return cone_cache[rel]

    # References from each tagged corollary body.
    for rel, items in blocks.items():
        text = stripped_cache[rel]
        visible, table = cone(rel), scope_table(text)
        for decl, start, end in items:
            if not decl.tagged or decl.kind == "megatheorem":
                continue
            scopes = scopes_at(table, start)
            for tok in set(REF_RE.findall(text[start:end])):
                decl.refs_mega |= mega_index.resolve(tok, rel, visible, scopes)
                decl.refs_cor |= cor_index.resolve(tok, rel, visible, scopes) - {decl.name}

    # Fixpoint: megatheorems reached through tagged corollaries.
    reach: dict[str, set[str]] = {k: set(d.refs_mega) for k, d in cors.items()}
    changed = True
    while changed:
        changed = False
        for key, decl in cors.items():
            before = len(reach[key])
            for other in decl.refs_cor:
                reach[key] |= reach.get(other, set())
            if len(reach[key]) != before:
                changed = True

    direct_files: dict[str, set[str]] = {m: set() for m in megas}
    trans_files: dict[str, set[str]] = {m: set() for m in megas}
    if only is None and not lint_only:
        # Only a file that declares or (transitively) imports a megatheorem or
        # a tagged corollary can refer to one, so the rest of the tree is not
        # read a second time.
        importers: dict[str, list[str]] = {}
        for rel, mods in imports.items():
            for nxt in mods:
                importers.setdefault(nxt, []).append(rel)
        relevant = {d.file for d in megas.values()} | {d.file for d in cors.values() if d.name}
        todo = list(relevant)
        while todo:
            for prev in importers.get(todo.pop(), ()):
                if prev not in relevant:
                    relevant.add(prev)
                    todo.append(prev)

        # Pass 2: file-level references across every file that can see one.
        lasts = mega_index.lasts() | cor_index.lasts()
        for rel in files:
            if rel not in relevant:
                continue
            if rel in blocks:
                # Attribute per declaration so a megatheorem's own statement is not a use.
                text = stripped_cache[rel]
                visible, table = cone(rel), scope_table(text)
                for decl, start, end in blocks[rel]:
                    if decl.kind == "megatheorem":
                        continue
                    if decl.tagged:
                        for m in decl.refs_mega:
                            direct_files[m].add(rel)
                        for m in reach[decl.key]:
                            trans_files[m].add(rel)
                        continue
                    scopes = scopes_at(table, start)
                    for tok in set(REF_RE.findall(text[start:end])):
                        for m in mega_index.resolve(tok, rel, visible, scopes):
                            direct_files[m].add(rel)
                            trans_files[m].add(rel)
                        for c in cor_index.resolve(tok, rel, visible, scopes):
                            for m in reach.get(c, ()):
                                trans_files[m].add(rel)
                continue
            raw = read_text(root / rel)
            # Cheap prefilter: most files mention no megatheorem or corollary name.
            if lasts.isdisjoint(WORD_RE.findall(raw)):
                continue
            text = strip_comments(raw)
            visible, scopes = cone(rel), all_scopes(scope_table(text))
            for tok in set(REF_RE.findall(text)):
                for m in mega_index.resolve(tok, rel, visible, scopes):
                    direct_files[m].add(rel)
                    trans_files[m].add(rel)
                for c in cor_index.resolve(tok, rel, visible, scopes):
                    for m in reach.get(c, ()):
                        trans_files[m].add(rel)

    # Import cones: does a file (transitively) import any megatheorem declaration?
    mega_files = {d.file for d in megas.values()}
    cone_memo: dict[str, bool] = {}

    def has_mega_in_cone(start: str) -> bool:
        if start in cone_memo:
            return cone_memo[start]
        seen, todo, hit = {start}, [start], False
        while todo:
            cur = todo.pop()
            if cur in mega_files or cone_memo.get(cur):
                hit = True
                break
            for nxt in imports.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        if hit:
            cone_memo[start] = True
        else:
            for s in seen:
                cone_memo[s] = False
        return hit

    lint: list[dict] = []
    for key, decl in sorted(cors.items(), key=lambda kv: (kv[1].file, kv[1].line)):
        if targets is not None and decl.file not in targets:
            continue
        if not has_mega_in_cone(decl.file):
            rule, level = RULE_CONE, "error"
            msg = "no megatheorem is declared in this file or anything it imports"
        elif not reach[key]:
            rule, level = RULE_REF, "warning"
            msg = "body names no megatheorem and no tagged corollary that reaches one"
        else:
            continue
        lint.append(
            {"rule": rule, "level": level, "file": decl.file, "line": decl.line,
             "declaration": decl.key, "message": msg}
        )

    summary: dict = {"files_scanned": len(files)}
    rows: list[dict] = []
    if targets is not None:
        summary["mode"] = "files"
        summary["files_checked"] = len(targets)
        summary["tagged_corollaries"] = sum(1 for d in cors.values() if d.file in targets)
    else:
        summary["mode"] = "lint-only" if lint_only else "full"
        summary["megatheorems"] = len(megas)
        summary["megatheorem_files"] = len(mega_files)
        summary["tagged_corollaries"] = len(cors)
    if targets is None and not lint_only:
        for name, decl in megas.items():
            direct_cors = sorted(k for k, d in cors.items() if name in d.refs_mega)
            all_cors = sorted(k for k, r in reach.items() if name in r)
            own_pkg = package_of(decl.file)
            dpk = sorted({package_of(f) for f in direct_files[name]})
            tpk = sorted({package_of(f) for f in trans_files[name]})
            rows.append(
                {
                    "name": name,
                    "file": decl.file,
                    "line": decl.line,
                    "package": own_pkg,
                    "status": "axiom-backed",
                    "direct_corollaries": direct_cors,
                    "transitive_corollaries": all_cors,
                    "direct_files": sorted(direct_files[name]),
                    "transitive_files": sorted(trans_files[name]),
                    "direct_packages": dpk,
                    "transitive_packages": tpk,
                    "external_packages": [p for p in tpk if p != own_pkg],
                }
            )
        rows.sort(
            key=lambda r: (
                -len(r["external_packages"]),
                -len(r["transitive_packages"]),
                -len(r["transitive_files"]),
                -len(r["transitive_corollaries"]),
                r["name"],
            )
        )
        summary["megatheorems_without_dependents"] = sum(
            1 for r in rows if not r["transitive_corollaries"] and not r["transitive_files"]
        )
    summary["lint_errors"] = sum(1 for f in lint if f["level"] == "error")
    summary["lint_warnings"] = sum(1 for f in lint if f["level"] == "warning")
    summary["ambiguous_name_resolutions"] = mega_index.ambiguous + cor_index.ambiguous
    return {"summary": summary, "megatheorems": rows, "lint": lint}


def render_markdown(report: dict, top: int | None = None, lint_limit: int | None = None) -> str:
    s = report["summary"]
    out = [
        "# PaperLib megatheorem dependency report",
        "",
        "Static text scan; names resolved by suffix matching, not by elaboration.",
        "Every listed megatheorem is still backed by its private `.megatheoremAx` axiom.",
        "",
        f"- Lean files scanned: {s['files_scanned']}",
    ]
    if s["mode"] == "files":
        out.append(f"- files checked: {s['files_checked']}")
    else:
        out.append(f"- megatheorems: {s['megatheorems']} in {s['megatheorem_files']} files")
    out.append(f"- `@[megatheorem_corollary]` declarations: {s['tagged_corollaries']}")
    if s["mode"] == "full":
        out.append(
            f"- megatheorems with no static dependents: {s['megatheorems_without_dependents']}"
        )
    out.append(f"- lint: {s['lint_errors']} errors, {s['lint_warnings']} warnings")
    if s["mode"] == "full":
        out += [
            "",
            "## Megatheorems ranked by dependents",
            "",
            "| # | megatheorem | declared in | corollaries (direct/all) | files | packages | other packages |",
            "|---|---|---|---|---|---|---|",
        ]
        rows = report["megatheorems"]
        shown = rows if top is None else rows[:top]
        for i, r in enumerate(shown, 1):
            out.append(
                f"| {i} | `{r['name']}` | {r['file']}:{r['line']} | "
                f"{len(r['direct_corollaries'])}/{len(r['transitive_corollaries'])} | "
                f"{len(r['transitive_files'])} | {len(r['transitive_packages'])} | "
                f"{len(r['external_packages'])} |"
            )
        if len(shown) < len(rows):
            out.append("")
            out.append(f"({len(rows) - len(shown)} more; rerun without --top or use --json.)")
    out += ["", "## Stale `@[megatheorem_corollary]` tag candidates", ""]
    if not report["lint"]:
        out.append("None.")
    lint = report["lint"]
    shown_lint = lint if lint_limit is None else lint[:lint_limit]
    for f in shown_lint:
        out.append(
            f"- {f['level']}: {f['file']}:{f['line']}: `{f['declaration']}`: "
            f"{f['message']} [{f['rule']}]"
        )
    if len(shown_lint) < len(lint):
        out.append(f"- ({len(lint) - len(shown_lint)} more; use --json.)")
    return "\n".join(out) + "\n"


def changed_files(root: Path, ref: str, source_dirs: tuple[str, ...]) -> list[str]:
    """Lean files under the source dirs that differ from git ``ref``."""
    cmd = ["git", "-C", str(root), "diff", "--name-only", "--diff-filter=ACMR", ref, "--"]
    proc = subprocess.run(cmd + list(source_dirs), capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise ValueError(proc.stderr.strip() or f"git diff against {ref} failed")
    return [line for line in proc.stdout.splitlines() if line.endswith(".lean")]


def to_rel(root: Path, raw: str) -> str:
    """Repo-relative posix path for a file named on the command line."""
    path = Path(raw)
    if not path.is_absolute() and not (root / path).exists():
        path = Path.cwd() / path
    if path.is_absolute():
        try:
            path = path.resolve().relative_to(root)
        except ValueError:
            return ""
    return path.as_posix()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root")
    parser.add_argument(
        "--source-dir", action="append", default=None,
        help="source directory relative to the root (repeatable; default: PaperLib)",
    )
    parser.add_argument("--json", action="store_true", help="emit JSON instead of markdown")
    parser.add_argument("--top", type=int, default=None, help="only show the top N megatheorems")
    parser.add_argument("--lint-limit", type=int, default=None, help="only show N lint findings")
    parser.add_argument("--output", type=Path, default=None, help="write the report to a file")
    parser.add_argument("--check", action="store_true", help="exit 1 when lint errors are found")
    parser.add_argument("--strict", action="store_true", help="with --check, warnings fail too")
    parser.add_argument(
        "--lint-only", action="store_true",
        help="lint the whole tree but skip the dependency ranking (faster)",
    )
    parser.add_argument(
        "--files", nargs="*", default=None, metavar="FILE",
        help="only lint these Lean files; reads just their import cones",
    )
    parser.add_argument(
        "--changed", default=None, metavar="REF",
        help="only lint Lean files that differ from this git ref",
    )
    args = parser.parse_args(argv)

    root = args.root.resolve()
    source_dirs = tuple(args.source_dir) if args.source_dir else DEFAULT_SOURCE_DIRS
    only: list[str] | None = None
    if args.files is not None:
        only = [to_rel(root, raw) for raw in args.files]
    if args.changed is not None:
        try:
            only = (only or []) + changed_files(root, args.changed, source_dirs)
        except ValueError as exc:
            parser.error(str(exc))
    report = analyze(root, source_dirs, only=only, lint_only=args.lint_only)
    if args.json:
        text = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    else:
        text = render_markdown(report, args.top, args.lint_limit)
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)

    if args.check:
        s = report["summary"]
        bad = s["lint_errors"] + (s["lint_warnings"] if args.strict else 0)
        if bad:
            print(
                f"megatheorem_report: {s['lint_errors']} error(s), {s['lint_warnings']} warning(s)",
                file=sys.stderr,
            )
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
