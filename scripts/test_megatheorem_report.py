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


if __name__ == "__main__":
    unittest.main()
