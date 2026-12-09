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

"""Unit tests for `scripts/discharged_megatheorems.py`."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import discharged_megatheorems as dm  # noqa: E402

OPEN_MOD = """module
public section
namespace PaperLib.Foo

/-- Still assumed (Author, 2001). -/
megatheorem open_result (n : Nat) : n = n

end PaperLib.Foo
"""

PROVED_MOD = """module
public section
namespace PaperLib.Foo
section Bar

/-- Now proved. -/
theorem Baz.proved_result (n : Nat) : n + 0 = n := by
  simp

private theorem hidden_result : True := trivial

end Bar
end PaperLib.Foo
"""

LAKEFILE = """name = "arxiv-{slug}"

[[require]]
name = "Mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "abc"

[[require]]
name = "PaperLib"
git = "https://github.com/google-deepmind/formal-papers.git"
rev = "v9.9.9"
"""

YAML = """version: "v0.4"

project:
  name: "arxiv-{slug}"

status:
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
{extra}  sorry_count: 0
  sorry_in_definitions: 0

review:
  status: "unreviewed"
"""


def _write(path: Path, text: str) -> None:
  path.parent.mkdir(parents=True, exist_ok=True)
  path.write_text(text, encoding="utf-8")


def _paper(root: Path, slug: str, axioms: list[str]) -> None:
  pkg = root / "arxiv" / slug
  _write(pkg / "lakefile.toml", LAKEFILE.format(slug=slug))
  _write(pkg / "formalization.yaml", YAML.format(slug=slug, extra="".join(f"    - {a}\n" for a in axioms)))


def _run(argv: list[str]) -> tuple[int, str]:
  buf = io.StringIO()
  with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
    rc = dm.main(argv)
  return rc, buf.getvalue()


class ScanDeclsTest(unittest.TestCase):

  def test_namespaces_sections_and_private(self) -> None:
    got = {(n, k) for n, k, _ in dm.scan_decls_in_text(PROVED_MOD + OPEN_MOD)}
    self.assertIn(("PaperLib.Foo.Baz.proved_result", "theorem"), got)
    self.assertIn(("PaperLib.Foo.open_result", "megatheorem"), got)
    self.assertNotIn(("PaperLib.Foo.hidden_result", "theorem"), got)

  def test_root_and_comments(self) -> None:
    text = ("namespace A\n-- theorem fake : True := trivial\ntheorem _root_.B.c : True := trivial\n"
            "lemma d : True := trivial\nend A\n")
    got = {n for n, _, _ in dm.scan_decls_in_text(text)}
    self.assertEqual(got, {"B.c", "A.d"})

  def test_wanted_filter_and_line(self) -> None:
    got = dm.scan_decls_in_text(PROVED_MOD, frozenset({"PaperLib.Foo.Baz.proved_result"}))
    self.assertEqual(got, [("PaperLib.Foo.Baz.proved_result", "theorem", 7)])


class ManifestTest(unittest.TestCase):

  def setUp(self) -> None:
    self.tmp = Path(tempfile.mkdtemp())

  def tearDown(self) -> None:
    shutil.rmtree(self.tmp)

  def test_pin(self) -> None:
    self.assertEqual(dm.paperlib_pin(LAKEFILE.format(slug="x")), "v9.9.9")
    self.assertEqual(dm.paperlib_pin('[[require]]\nname = "Mathlib"\nrev = "a"\n'), "")

  def test_status_axioms_layouts(self) -> None:
    f = self.tmp / "formalization.yaml"
    _write(f, YAML.format(slug="a", extra="    - PaperLib.Foo.x\n"))
    self.assertEqual(dm.status_axioms(f), ["propext", "Classical.choice", "Quot.sound", "PaperLib.Foo.x"])
    _write(f, 'version: "v0.4"\n\nstatus:\n  axioms: []\n  sorry_count: 0\n')
    self.assertEqual(dm.status_axioms(f), [])
    _write(f, 'version: "v0.4"\n\nstatus:\n  axioms: ["propext", "PaperLib.Foo.y"]\n  sorry_count: 0\n')
    self.assertEqual(dm.status_axioms(f), ["propext", "PaperLib.Foo.y"])
    _write(f, 'version: "v0.4"\n\nproject:\n  name: "x"\n')
    self.assertEqual(dm.status_axioms(f), [])


class EndToEndTest(unittest.TestCase):

  def setUp(self) -> None:
    self.tmp = Path(tempfile.mkdtemp())
    self.repo = self.tmp / "formal-papers"
    _write(self.repo / "PaperLib" / "Foo" / "Open.lean", OPEN_MOD)
    _write(self.repo / "PaperLib" / "Foo" / "Proved.lean", PROVED_MOD)
    self.papers = self.tmp / "formal-papers-2099"
    _paper(self.papers, "2099.00001", ["PaperLib.Foo.Baz.proved_result"])
    _paper(self.papers, "2099.00002", ["PaperLib.Foo.Baz.proved_result", "PaperLib.Foo.open_result"])
    _paper(self.papers, "2099.00003", ["PaperLib.Foo.gone_result"])
    _paper(self.papers, "2099.00004", ["PaperLib.Foo.open_result"])
    _paper(self.papers, "2099.00005", [])
    _write(self.papers / "formalization.yaml", 'version: "v0.4"\n')  # repo-root manifest, no lakefile

  def tearDown(self) -> None:
    shutil.rmtree(self.tmp)

  def _report(self) -> dict:
    rc, out = _run(["--repo-root", str(self.repo), "--papers", str(self.papers), "--format", "json"])
    self.assertEqual(rc, 0)
    return json.loads(out)

  def test_verdicts(self) -> None:
    rep = self._report()
    self.assertEqual(rep["papers_scanned"], 5)
    self.assertEqual(rep["papers_with_megatheorems"], 4)
    self.assertEqual(rep["pins"], {"v9.9.9": 5})
    self.assertEqual(rep["live_megatheorems"], 1)
    self.assertEqual([r["path"] for r in rep["clears"]], ["formal-papers-2099/arxiv/2099.00001"])
    self.assertEqual([r["path"] for r in rep["partial"]], ["formal-papers-2099/arxiv/2099.00002"])
    self.assertEqual(rep["partial"][0]["open"], ["PaperLib.Foo.open_result"])
    self.assertEqual([r["path"] for r in rep["stale"]], ["formal-papers-2099/arxiv/2099.00003"])
    disc = {d["name"]: d for d in rep["discharged"]}
    self.assertEqual(disc["PaperLib.Foo.Baz.proved_result"]["status"], "proved")
    self.assertEqual(disc["PaperLib.Foo.Baz.proved_result"]["declared_at"], "PaperLib/Foo/Proved.lean:7")
    self.assertEqual(len(disc["PaperLib.Foo.Baz.proved_result"]["papers"]), 2)
    self.assertEqual(disc["PaperLib.Foo.gone_result"]["status"], "missing")
    self.assertNotIn("PaperLib.Foo.open_result", disc)

  def test_demand(self) -> None:
    rep = self._report()
    self.assertEqual(rep["open_unlisted"], 0)
    self.assertEqual(
        [(r["name"], r["works_freed"], r["works_listing"], r["declared_at"]) for r in rep["demand"]],
        [("PaperLib.Foo.open_result", 2, 2, "PaperLib/Foo/Open.lean:6")],
    )

  def test_markdown_and_fail_flag(self) -> None:
    rc, md = _run(["--repo-root", str(self.repo), "--papers", str(self.papers), "--format", "markdown"])
    self.assertEqual(rc, 0)
    self.assertIn("| `PaperLib.Foo.Baz.proved_result` | proved | `PaperLib/Foo/Proved.lean:7` | 2 |", md)
    self.assertIn("**Works that clear on a pin bump (1)**", md)
    self.assertIn("| `PaperLib.Foo.open_result` | 2 | 2 | `PaperLib/Foo/Open.lean:6` |", md)
    rc, _ = _run(["--repo-root", str(self.repo), "--papers", str(self.papers), "--fail-on-clearable"])
    self.assertEqual(rc, 1)

  def test_requires_an_input(self) -> None:
    with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
      dm.main(["--repo-root", str(self.repo)])

  def _discharge_in_git(self) -> None:
    """Commits Proved.lean as a megatheorem (tag `before`), then as a theorem."""
    env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.com",
           "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com"}

    def git(*args: str) -> None:
      subprocess.run(["git", "-C", str(self.repo), *args], check=True, capture_output=True, env=env)

    proved = self.repo / "PaperLib" / "Foo" / "Proved.lean"
    proved.write_text(PROVED_MOD.replace("theorem Baz.proved_result", "megatheorem Baz.proved_result"),
                      encoding="utf-8")
    git("init", "-q")
    git("add", "-A")
    git("commit", "-q", "-m", "before")
    git("tag", "before")
    proved.write_text(PROVED_MOD, encoding="utf-8")
    git("commit", "-q", "-am", "discharge")

  @unittest.skipIf(shutil.which("git") is None, "git not installed")
  def test_since_revision_in_git_repo(self) -> None:
    self._discharge_in_git()
    rc, out = _run(["--repo-root", str(self.repo), "--since", "before", "--format", "json"])
    self.assertEqual(rc, 0)
    rep = json.loads(out)
    self.assertEqual(rep["since"], "before")
    self.assertEqual([(d["name"], d["status"], d["was_at"]) for d in rep["discharged"]],
                     [("PaperLib.Foo.Baz.proved_result", "proved", "PaperLib/Foo/Proved.lean")])
    self.assertNotIn("papers_scanned", rep)
    rc, text = _run(["--repo-root", str(self.repo), "--since", "before"])
    self.assertIn("proved   PaperLib.Foo.Baz.proved_result  [PaperLib/Foo/Proved.lean:7]\n", text)
    with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
      dm.main(["--repo-root", str(self.repo), "--since", "no-such-ref"])

  @unittest.skipIf(shutil.which("git") is None, "git not installed")
  def test_only_since(self) -> None:
    self._discharge_in_git()
    base = ["--repo-root", str(self.repo), "--papers", str(self.papers), "--since", "before", "--only-since"]
    rc, out = _run([*base, "--format", "json"])
    self.assertEqual(rc, 0)
    rep = json.loads(out)
    # gone_result was never a megatheorem at `before`, so it and its work stay out.
    self.assertEqual([d["name"] for d in rep["discharged"]], ["PaperLib.Foo.Baz.proved_result"])
    self.assertEqual([r["path"] for r in rep["clears"]], ["formal-papers-2099/arxiv/2099.00001"])
    self.assertEqual([r["path"] for r in rep["partial"]], ["formal-papers-2099/arxiv/2099.00002"])
    self.assertEqual(rep["stale"], [])
    self.assertEqual(rep["papers_scanned"], 5)
    self.assertNotIn("demand", rep)
    rc, md = _run([*base, "--format", "markdown"])
    self.assertIn("### Megatheorems discharged since `before`", md)
    self.assertIn("**Works that clear on a pin bump (1)**", md)
    self.assertNotIn("Most-needed", md)
    rc, md = _run(["--repo-root", str(self.repo), "--since", "HEAD", "--only-since", "--format", "markdown"])
    self.assertEqual(rc, 0)
    self.assertIn("No megatheorem was discharged or removed.", md)
    with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
      dm.main(["--repo-root", str(self.repo), "--papers", str(self.papers), "--only-since"])


if __name__ == "__main__":
  unittest.main()
