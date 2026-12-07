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

"""Unit tests for scripts/megatheorem_report.py."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import megatheorem_report as mr  # noqa: E402

PILLAR = """module

public import Mathlib

/-!
# Pillar

Mentions megatheorem big_missing_pillar in prose only.
-/

namespace PaperLib.Demo

/-- A missing pillar. -/
megatheorem big_missing_pillar.{u} (n : Nat) :
    n = n

/-- Direct corollary. -/
@[megatheorem_corollary]
theorem direct_cor (n : Nat) : n = n :=
  big_missing_pillar n

@[simp, megatheorem_corollary] theorem second_cor (n : Nat) : n = n := by
  exact direct_cor n

/-- Proved without the pillar: the tag is stale. -/
@[megatheorem_corollary]
theorem stale_cor (n : Nat) : n + 0 = n := by
  -- big_missing_pillar is only named in this comment
  simp

theorem untagged (n : Nat) : n = n := rfl

end PaperLib.Demo
"""

USER = """module

public import PaperLib.Area.Pkg.Pillar

namespace PaperLib.Other

theorem uses_cor (n : Nat) : n = n := PaperLib.Demo.second_cor n

end PaperLib.Other
"""

ISLAND = """module

public import Mathlib

namespace PaperLib.Island

@[megatheorem_corollary]
theorem lonely (n : Nat) : n = n := rfl

end PaperLib.Island
"""


def make_tree(root: Path) -> None:
    files = {
        "PaperLib/Area/Pkg/Pillar.lean": PILLAR,
        "PaperLib/Area/OtherPkg/User.lean": USER,
        "PaperLib/Area/IslandPkg/Island.lean": ISLAND,
        "PaperLib/Meta/Megatheorem.lean": "megatheorem not_a_real_one : True\n",
    }
    for rel, text in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


class TestStripComments(unittest.TestCase):
    def test_preserves_offsets_and_removes_comments(self) -> None:
        text = 'a /- x /- y -/ z -/ b -- megatheorem c\n"megatheorem s" d\n'
        stripped = mr.strip_comments(text)
        self.assertEqual(len(stripped), len(text))
        self.assertEqual(stripped.count("\n"), text.count("\n"))
        self.assertNotIn("megatheorem", stripped)
        self.assertIn("a ", stripped)
        self.assertIn(" b ", stripped)
        self.assertIn(" d", stripped)


class TestAnalyze(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        make_tree(self.root)
        self.report = mr.analyze(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_finds_megatheorem_and_skips_meta(self) -> None:
        megas = self.report["megatheorems"]
        self.assertEqual([m["name"] for m in megas], ["PaperLib.Demo.big_missing_pillar"])
        self.assertEqual(megas[0]["file"], "PaperLib/Area/Pkg/Pillar.lean")
        self.assertEqual(megas[0]["line"], 14)
        self.assertEqual(megas[0]["status"], "axiom-backed")

    def test_direct_and_transitive_corollaries(self) -> None:
        mega = self.report["megatheorems"][0]
        self.assertEqual(mega["direct_corollaries"], ["PaperLib.Demo.direct_cor"])
        self.assertEqual(
            mega["transitive_corollaries"],
            ["PaperLib.Demo.direct_cor", "PaperLib.Demo.second_cor"],
        )

    def test_packages_include_transitive_users(self) -> None:
        mega = self.report["megatheorems"][0]
        self.assertEqual(mega["direct_packages"], ["PaperLib/Area/Pkg"])
        self.assertEqual(
            mega["transitive_packages"], ["PaperLib/Area/OtherPkg", "PaperLib/Area/Pkg"]
        )
        self.assertEqual(mega["external_packages"], ["PaperLib/Area/OtherPkg"])

    def test_lint_flags_stale_tags(self) -> None:
        found = {(f["declaration"], f["rule"], f["level"]) for f in self.report["lint"]}
        self.assertEqual(
            found,
            {
                ("PaperLib.Demo.stale_cor", mr.RULE_REF, "warning"),
                ("PaperLib.Island.lonely", mr.RULE_CONE, "error"),
            },
        )
        self.assertEqual(self.report["summary"]["tagged_corollaries"], 4)

    def test_attribute_command_tags_declaration(self) -> None:
        path = self.root / "PaperLib/Area/Pkg/Late.lean"
        path.write_text(
            "module\n\npublic import PaperLib.Area.Pkg.Pillar\n\nnamespace PaperLib.Demo\n\n"
            "theorem late (n : Nat) : n = n := big_missing_pillar n\n\n"
            "attribute [megatheorem_corollary] late\n\nend PaperLib.Demo\n",
            encoding="utf-8",
        )
        report = mr.analyze(self.root)
        self.assertIn("PaperLib.Demo.late", report["megatheorems"][0]["direct_corollaries"])


DOTTED = """module

public import PaperLib.Area.Pkg.Pillar

namespace PaperLib.Demo

structure Stmt : Prop where
  out : True

theorem Stmt.same_name (h : Stmt) : True := h.out

@[megatheorem_corollary]
theorem stmt_holds : Stmt := by
  have := big_missing_pillar 0
  exact ⟨trivial⟩

/-- Dot notation on a tagged corollary; the projection shares this name. -/
@[megatheorem_corollary]
theorem same_name : True := stmt_holds.same_name

end PaperLib.Demo
"""

LEFT = "module\n\nnamespace PaperLib.Left\n\nmegatheorem pillar : True\n\nend PaperLib.Left\n"
RIGHT = "module\n\nnamespace PaperLib.Right\n\nmegatheorem pillar : True\n\nend PaperLib.Right\n"
BOTH = """module

public import PaperLib.Left.Pkg.A
public import PaperLib.Right.Pkg.B

namespace PaperLib.Left

@[megatheorem_corollary]
theorem in_namespace : True := pillar

end PaperLib.Left

namespace PaperLib.Use

open PaperLib.Right in
@[megatheorem_corollary]
theorem via_open : True := pillar

end PaperLib.Use
"""


def write_files(root: Path, files: dict[str, str]) -> None:
    for rel, text in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


class TestResolution(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        make_tree(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_dot_notation_on_tagged_prefix_is_a_reference(self) -> None:
        write_files(self.root, {"PaperLib/Area/Pkg/Dotted.lean": DOTTED})
        report = mr.analyze(self.root)
        self.assertNotIn("PaperLib.Demo.same_name", {f["declaration"] for f in report["lint"]})
        self.assertIn("PaperLib.Demo.same_name", report["megatheorems"][0]["transitive_corollaries"])

    def test_dot_notation_ignores_enclosing_namespace(self) -> None:
        # `x.same` inside `namespace Wide` is `Narrow.same` when `x : Narrow`.
        text = """module

public import PaperLib.Area.Pkg.Pillar

namespace PaperLib.Demo

@[megatheorem_corollary]
theorem Narrow.same (x : Narrow) : True := by
  have := big_missing_pillar 0
  trivial

namespace Wide

@[megatheorem_corollary]
theorem same (w : Wide) : True := w.toNarrow.same

@[megatheorem_corollary]
theorem piped (w : Wide) : True := (id w.toNarrow) |>.same

end Wide

end PaperLib.Demo
"""
        write_files(self.root, {"PaperLib/Area/Pkg/Receiver.lean": text})
        report = mr.analyze(self.root)
        flagged = {f["declaration"] for f in report["lint"]}
        self.assertNotIn("PaperLib.Demo.Wide.same", flagged)
        self.assertNotIn("PaperLib.Demo.Wide.piped", flagged)
        mega = report["megatheorems"][0]
        self.assertEqual(mega["direct_corollaries"].count("PaperLib.Demo.Narrow.same"), 1)
        self.assertIn("PaperLib.Demo.Wide.piped", mega["transitive_corollaries"])

    def test_namespace_and_open_pick_between_equal_short_names(self) -> None:
        write_files(
            self.root,
            {
                "PaperLib/Left/Pkg/A.lean": LEFT,
                "PaperLib/Right/Pkg/B.lean": RIGHT,
                "PaperLib/Use/Pkg/C.lean": BOTH,
            },
        )
        report = mr.analyze(self.root)
        direct = {m["name"]: m["direct_corollaries"] for m in report["megatheorems"]}
        self.assertEqual(direct["PaperLib.Left.pillar"], ["PaperLib.Left.in_namespace"])
        self.assertEqual(direct["PaperLib.Right.pillar"], ["PaperLib.Use.via_open"])
        self.assertEqual(report["summary"]["ambiguous_name_resolutions"], 0)

    def test_name_without_import_is_not_a_reference(self) -> None:
        far = "module\n\ntheorem far (n : Nat) : n = n := big_missing_pillar n\n"
        write_files(self.root, {"PaperLib/Area/FarPkg/Far.lean": far})
        mega = mr.analyze(self.root)["megatheorems"][0]
        self.assertNotIn("PaperLib/Area/FarPkg/Far.lean", mega["transitive_files"])

    def test_scope_table_follows_namespace_section_and_open(self) -> None:
        text = "W\nnamespace A.B\nsection\nopen C D hiding x\nX\nend\nY\nend A.B\nopen scoped E in\nZ\n"
        table = mr.scope_table(text)
        self.assertEqual(
            mr.scopes_at(table, text.index("X")),
            frozenset({"", "A", "A.B", "C", "D", "A.C", "A.D", "A.B.C", "A.B.D"}),
        )
        self.assertEqual(mr.scopes_at(table, text.index("Y")), frozenset({"", "A", "A.B"}))
        self.assertEqual(mr.scopes_at(table, text.index("Z")), frozenset({"", "E"}))
        self.assertEqual(mr.scopes_at(table, text.index("W")), frozenset({""}))
        self.assertIn("A.B.D", mr.all_scopes(table))


class TestReadSource(unittest.TestCase):
    def test_head_stops_at_module_docstring(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "X.lean"
            path.write_bytes(b"module\r\n\r\npublic import A.B\r\n\r\n/-!\r\nimport Not.This\r\n-/\r\n")
            head, text = mr.read_source(path)
            self.assertEqual([m.group("mod") for m in mr.IMPORT_RE.finditer(head)], ["A.B"])
            self.assertIsNone(text)
            path.write_bytes(b"import A.B\r\nmegatheorem foo : True\r\n")
            head, text = mr.read_source(path)
            self.assertEqual(text, "import A.B\nmegatheorem foo : True\n")
            self.assertEqual(head, text)


class TestModes(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        make_tree(self.root)
        write_files(self.root, {"PaperLib/Area/Pkg/Dotted.lean": DOTTED})
        self.full = mr.analyze(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_lint_only_matches_full_lint(self) -> None:
        report = mr.analyze(self.root, lint_only=True)
        self.assertEqual(report["lint"], self.full["lint"])
        self.assertEqual(report["megatheorems"], [])
        self.assertEqual(report["summary"]["megatheorems"], 1)
        self.assertIn("lint: 1 errors, 1 warnings", mr.render_markdown(report))

    def test_files_mode_matches_full_lint_per_file(self) -> None:
        files = mr.iter_lean_files(self.root, mr.DEFAULT_SOURCE_DIRS)
        self.assertEqual(mr.analyze(self.root, only=files)["lint"], self.full["lint"])
        for rel in files:
            report = mr.analyze(self.root, only=[rel])
            self.assertEqual(report["lint"], [f for f in self.full["lint"] if f["file"] == rel])
            self.assertEqual(report["summary"]["mode"], "files")

    def test_files_mode_reads_only_the_import_cone(self) -> None:
        island = "PaperLib/Area/IslandPkg/Island.lean"
        report = mr.analyze(self.root, only=[island, "PaperLib/Meta/Megatheorem.lean", "nope.lean"])
        self.assertEqual(report["summary"]["files_scanned"], 1)
        self.assertEqual(report["summary"]["files_checked"], 1)
        self.assertEqual([f["rule"] for f in report["lint"]], [mr.RULE_CONE])
        self.assertIn("files checked: 1", mr.render_markdown(report))


class TestCli(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        make_tree(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run(self, *args: str) -> tuple[int, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = mr.main(["--root", str(self.root), *args])
        return code, out.getvalue()

    def test_markdown_and_json(self) -> None:
        code, text = self._run()
        self.assertEqual(code, 0)
        self.assertIn("PaperLib.Demo.big_missing_pillar", text)
        self.assertIn(mr.RULE_CONE, text)
        code, text = self._run("--json")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(text)["summary"]["megatheorems"], 1)

    def test_check_exit_codes(self) -> None:
        self.assertEqual(self._run("--check")[0], 1)
        (self.root / "PaperLib/Area/IslandPkg/Island.lean").unlink()
        self.assertEqual(self._run("--check")[0], 0)
        self.assertEqual(self._run("--check", "--strict")[0], 1)

    def test_files_and_lint_only_flags(self) -> None:
        island = "PaperLib/Area/IslandPkg/Island.lean"
        self.assertEqual(self._run("--check", "--files", island)[0], 1)
        self.assertEqual(self._run("--check", "--files", str(self.root / island))[0], 1)
        user = "PaperLib/Area/OtherPkg/User.lean"
        self.assertEqual(self._run("--check", "--strict", "--files", user)[0], 0)
        self.assertEqual(self._run("--check", "--files")[0], 0)
        code, text = self._run("--check", "--lint-only", "--json")
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(text)["summary"]["mode"], "lint-only")

    @unittest.skipUnless(shutil.which("git"), "git not available")
    def test_changed_lints_files_that_differ_from_ref(self) -> None:
        git = ["git", "-C", str(self.root)]
        subprocess.run(git + ["init", "-q"], check=True)
        subprocess.run(git + ["add", "-A"], check=True)
        empty_tree = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
        code, text = self._run("--check", "--json", "--changed", empty_tree)
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(text)["summary"]["files_checked"], 3)
        with self.assertRaises(SystemExit):
            self._run("--changed", "no-such-ref")


if __name__ == "__main__":
    unittest.main()
