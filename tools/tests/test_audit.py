"""Fast controls for the repository checks. All deliberate changes use temporary files."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
LINKS = runpy.run_path(str(ROOT / "tools/check_links.py"))
INDEX = runpy.run_path(str(ROOT / "tools/transport_index.py"))
LEAN = runpy.run_path(str(ROOT / "ongoing/six-point/audit.py"))
LAKE = runpy.run_path(str(ROOT / "tools/lean_projects.py"))


class Sandbox(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)

    def put(self, path, text):
        dest = self.root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8", newline="\n")


class GuideControls(Sandbox):
    def setUp(self):
        super().setUp()
        self.put("tools/snapshot.sha256", "")
        self.put("README.md", "[Read](guide/#two-words)")
        self.put("guide/README.md", "## Two words\n[Source](Test.lean#L1-L2)")
        self.put("guide/Test.lean", "import Alpha\nimport Beta\n")

    def check(self):
        with redirect_stdout(StringIO()):
            LINKS["audit"](self.root)

    def test_exact_case_and_links(self):
        self.check()
        self.put("README.md", "[Read](Guide/#two-words)")
        with self.assertRaisesRegex(SystemExit, "wrong case"):
            self.check()

    def test_missing_section(self):
        self.put("README.md", "[Read](guide/#other-name)")
        with self.assertRaisesRegex(SystemExit, "missing section"):
            self.check()

    def test_bad_line_range(self):
        self.put("guide/README.md", "## Two words\n[Source](Test.lean#L1-L3)")
        with self.assertRaisesRegex(SystemExit, "invalid source lines"):
            self.check()

    def test_qualified_lean_name_and_line(self):
        path = "ongoing/six-point/Test.lean"
        self.put(path, "namespace A.Model\ntheorem lift : True := by trivial\n")
        original = "[Model.lift](" + path + "#L2)"
        self.put("guide/README.md", "## Two words\n[Read](../README.md)")
        self.put("README.md", "[Read](guide/)\n" + original)
        self.check()
        for changed in (original.replace("Model.", "Test."), original.replace("#L2", "#L1")):
            self.put("README.md", "[Read](guide/)\n" + changed)
            with self.assertRaisesRegex(SystemExit, "Test.lean"):
                self.check()

    def test_unreachable_and_ignored_cache(self):
        self.put("guide/.lake/packages/x/README.md", "[link](missing)")
        self.check()
        self.put("guide/lost.md", "# Lost")
        with self.assertRaisesRegex(SystemExit, "unreachable"):
            self.check()

    def test_archived_fallback_requires_identical_bytes(self):
        original = "foundation/source/work/Note.md"
        excerpt = "projects/test/companion/Note.md"
        self.put("tools/snapshot.sha256", f"hash  {original}\nhash  {excerpt}\n")
        for path in (original, excerpt):
            self.put(path, "[Source](Entry.lean)")
        self.put("foundation/source/work/Entry.lean", "import Alpha")
        self.check()
        self.put(excerpt, "Updated [Source](Entry.lean)")
        with self.assertRaisesRegex(SystemExit, "missing path"):
            self.check()


class AuditControls(Sandbox):
    def test_compiler_reports(self):
        read = INDEX["recorded_axioms"]
        self.assertEqual(read("T", "'T' does not depend on any axioms"), "none")
        self.assertEqual(read("T", "'T' depends on axioms: [propext]"), "propext")
        with self.assertRaisesRegex(SystemExit, "Additional axiom"):
            read("T", "'T' depends on axioms: [unlisted]")
        with self.assertRaisesRegex(SystemExit, "Wrong axiom entry"):
            read("T", "'Other' depends on axioms: [propext]")

    def test_compilation_receipt(self):
        complete = "[1/2] Beta\n[2/2] Alpha\nJoint audit complete\n"
        self.put("lean.log", complete)
        INDEX["check_run"](self.root, ["Alpha", "Beta"])
        for altered in (complete.replace("Beta", "Alpha"), complete.replace("2/2", "1/2"),
                        complete.replace("Joint audit complete", "")):
            self.put("lean.log", altered)
            with self.assertRaises(SystemExit):
                INDEX["check_run"](self.root, ["Alpha", "Beta"])

    def test_incomplete_export(self):
        conf = {"check_batches": LEAN["check_batches"], "ENDPOINTS": 1}
        log = "\n".join(("Checking batch 1/1", "Exporting SixPointAudit with 1 theorems",
                         "10 " + "a" * 64, "Checked 8 declarations with no errors",
                         "Nanoda checked 1 endpoints", "Lean default kernel accepts the solution",
                         "Lean paranoid checked the export", "Checked all 1 theorems across 1 exports"))
        self.put("lean.log", log)
        self.assertEqual(INDEX["partition"](conf, ["M.t"], self.root), [1])
        for phrase in ("1 endpoints", "checked the export", "accepts the solution", "1/1"):
            self.put("lean.log", log.replace(phrase, "wrong"))
            with self.assertRaises(SystemExit):
                INDEX["partition"](conf, ["M.t"], self.root)

    def test_windows_batch_limit(self):
        batches = []
        # A non-BMP character consumes two UTF-16 code units.
        names = ["A" * 25997, "\U0001d538", "M.t"]
        with redirect_stdout(StringIO()):
            LEAN["check_batches"](lambda _, __, group: batches.append(group), None, "M", names)
        self.assertEqual(batches, [names[:1], names[1:]])

    def test_dependency_order(self):
        folder = self.root / "ongoing/six-point"
        text = "namespace M\ntheorem a : True := by trivial\n#print axioms a\n"
        self.put("ongoing/six-point/Alpha.lean", text)
        self.put("ongoing/six-point/Beta.lean", "import Alpha\n" + text.replace("M", "N"))
        inventory = LEAN["inventory"]
        with patch.dict(inventory.__globals__, HERE=folder, MODULES=("Alpha", "Beta"), ENDPOINTS=2):
            self.assertEqual(inventory()[0]["Beta"], {"Alpha"})
            self.put("ongoing/six-point/Alpha.lean", "import Beta\n" + text)
            with self.assertRaisesRegex(ValueError, "imports later"):
                inventory()
            self.put("ongoing/six-point/Alpha.lean", text.replace("axioms a", "axioms b"))
            with self.assertRaisesRegex(ValueError, "theorem list mismatch"):
                inventory()

    def test_build_includes_the_extra_library(self):
        row = {"project": "test", "directory": "lean", "entry": "Audit.lean",
               "build_target": "Audit OAI", "verifier": ""}
        self.put("lean/Audit.lean", "import Research\n")
        check = LAKE["check_project"]
        with patch.dict(check.__globals__, {"ROOT": self.root}), \
                patch.object(subprocess, "run") as process, redirect_stdout(StringIO()):
            check(row, False)
        process.assert_called_once_with(["lake", "build", "Audit", "OAI"], check=True)

    def test_two_incompatible_roots_use_separate_exports(self):
        calls = []
        entries = {"Main.t": ("Main", "", 0), "Counter.t": ("BSCountermodel", "", 0)}
        verifier = {"inventory": lambda: entries, "endpoints": ["Main.t"],
                    "batches": lambda names: [names]}
        shared = {"export": lambda out, mod, names: calls.append((mod, names))}
        row = {"entry": "Main.lean", "verifier": "sample.py"}
        with patch.object(runpy, "run_path", side_effect=[verifier, shared]), redirect_stdout(StringIO()):
            LAKE["check_inventory"](row, self.root)
        self.assertEqual(calls, [("BSCountermodel", ["Counter.t"]), ("Main", ["Main.t"])])


class PaperControls(Sandbox):
    def test_text_fallback_keeps_signs_and_inline_hyphens(self):
        body = runpy.run_path(str(ROOT / "tools/check_papers.py"))["body"]
        self.assertEqual(body("bound-\ned   size"), body("bounded size"))
        self.assertEqual(body("Soulé"), body("Soule\u0301"))
        self.assertNotEqual(body("x - 1"), body("x + 1"))
        self.assertNotEqual(body("x − 1"), body("x 1"))
        self.assertNotEqual(body("non-zero"), body("nonzero"))


class ReplayControls(Sandbox):
    def test_only_text_newlines_are_normalized(self):
        compare = runpy.run_path(str(ROOT / "tools/replay_early.py"))["compare"]
        for name in ("moves.json", "table.tsv", "trace.txt"):
            self.put(name, "1\n2\n")
            with redirect_stdout(StringIO()):
                compare(self.root, name, b"1\r\n2\r\n")
            with self.assertRaisesRegex(SystemExit, "mismatch"):
                compare(self.root, name, b"1\r\n3\r\n")
        self.put("cells.csv", "1,2\n")
        with self.assertRaisesRegex(SystemExit, "mismatch"):
            compare(self.root, "cells.csv", b"1,2\r\n")


class CertificateExample(Sandbox):
    def command(self, name, *args, valid=True):
        script = ROOT / "ongoing/six-point" / (name + ".py")
        run = subprocess.run([sys.executable, "-X", "utf8", "-B", str(script), *args],
                             capture_output=True, cwd=self.root, encoding="utf-8")
        self.assertEqual(run.returncode == 0, valid, run.stderr)
        return run.stdout if valid else run.stderr

    def test_published_example_and_exclusive_output(self):
        sample = str(ROOT / "ongoing/six-point/example-25.json")
        out = self.root / "certificate.json"
        self.command("solve", sample, "2", "--output", str(out))
        saved = out.read_bytes()
        self.assertIn("3 signed pentads, 2 terms", self.command("verify", str(out)))
        self.assertIn("already exists", self.command("solve", sample, "2", "--output",
                                                     str(out), valid=False))
        self.assertEqual(out.read_bytes(), saved)
        self.assertIn("No filling within budget", self.command("solve", sample, "1", valid=False))

    def test_empty_input_is_not_verification(self):
        self.put("empty.jsonl", "")
        self.assertIn("empty certificate", self.command("verify", "empty.jsonl", valid=False))
        self.assertIn("required", self.command("verify", valid=False))


if __name__ == "__main__":
    unittest.main()
