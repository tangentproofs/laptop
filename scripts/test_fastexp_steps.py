#!/usr/bin/env python3
"""Tests for the fast exponentiation steps. No Lean and no network:

    python3 scripts/test_fastexp_steps.py

`python3 scripts/fastexp_steps.py --check` is the check against Lean itself.
"""
import glob, json, os, re, tempfile, unittest
from unittest import mock

import fastexp_steps as fs

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
JSON = f"{fs.DOC}/hehner-fast-exp.steps.json"


def read(path):
    with open(path) as f:
        return f.read()


class Committed(unittest.TestCase):
    """The committed files agree with each other."""

    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(ROOT)
        self.data = json.loads(read(JSON))
        self.steps = self.data["steps"]

    def test_code_and_narration_are_current(self):
        meta = json.loads(read(f"{fs.DOC}/narration.json"))
        self.assertEqual([s["file"] for s in self.steps], sorted(glob.glob(f"{fs.STEPS}/Step*.lean")))
        self.assertEqual(len(meta), len(self.steps))
        for m, s in zip(meta, self.steps):
            self.assertEqual(read(s["file"]), s["code"], s["id"])
            self.assertEqual(m, {k: s[k] for k in m}, s["id"])
        self.assertEqual(self.data["lean_toolchain"], read("lean-toolchain").strip())

    def test_every_sorry_has_one_item_at_its_place(self):
        for s in self.steps:
            want = [(n, m.start()) for n, line in enumerate(s["code"].split("\n"), 1)
                    for m in re.finditer(r"\bsorry\b", line)]
            got = sorted((g["line"], g["col"]) for g in s["holes"] + s["goals"])
            self.assertEqual(want, got, s["id"])

    def test_last_step_is_complete(self):
        last = self.steps[-1]
        self.assertNotIn("sorry", last["code"])
        self.assertEqual([], last["holes"] + last["goals"])

    def test_slides_in_order(self):
        at = 1
        for s in self.steps:
            a, b = s["slides"]
            self.assertTrue(at <= a <= at + 1 and a <= b, s["id"])
            at = b
        self.assertEqual(56, at)

    def test_diff(self):
        prev = {"goals": set(), "holes": set()}
        for s in self.steps:
            for k in prev:
                now = {g["id"] for g in s[k]}
                self.assertEqual(now - prev[k], set(s["diff"][f"{k}_opened"]), s["id"])
                self.assertEqual(prev[k] - now, set(s["diff"][f"{k}_closed"]), s["id"])
                prev[k] = now

    def test_storyboard_shows_the_same_goals(self):
        text = read(f"{fs.DOC}/storyboard.md")
        for s in self.steps:
            part = re.search(rf"### {s['id']}: .*?(?=\n##|\Z)", text, re.S)[0]
            items = s["holes"] + s["goals"]
            for g in items:
                self.assertIn(g["text"], part, s["id"])
            self.assertEqual(len(items), part.count("⊢"), s["id"])
            self.assertIn(f"{s['dur']} s)", part.split("\n")[0])
        self.assertIn(f"Length: {sum(s['dur'] for s in self.steps)} seconds", text)


class Script(unittest.TestCase):
    """The script refuses bad input and then keeps the old JSON."""

    GOAL = {"decl": "A.refineZ", "line": 1, "col": 0, "hyps": [], "target": "Refinement Z",
            "text": "⊢ Refinement Z"}

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        os.makedirs(fs.DOC)
        os.makedirs(fs.STEPS)
        self.write("lean-toolchain", "x\n")
        self.write(JSON, "old")
        self.sources("sorry\n", "done\n")

    def write(self, path, text):
        with open(path, "w") as f:
            f.write(text)

    def sources(self, *codes):
        m = {"slides": [1, 1], "title": "t", "dur": 1, "refinement": {}, "narration": "n"}
        self.write(f"{fs.DOC}/narration.json", json.dumps([m] * len(codes)))
        for n, c in enumerate(codes, 1):
            self.write(f"{fs.STEPS}/Step{n:02d}.lean", c)

    def run_with(self, *found, args=()):
        with mock.patch.object(fs, "extract", side_effect=list(found)), mock.patch("builtins.print"):
            fs.main(list(args))

    def refused(self, *found, args=()):
        with self.assertRaises(SystemExit) as e:
            self.run_with(*found, args=args)
        self.assertTrue(e.exception.code)
        self.assertEqual("old", read(JSON))
        self.assertEqual([], glob.glob(f"{fs.DOC}/*.tmp"))

    def test_writes_then_check_passes(self):
        self.run_with([self.GOAL], [])
        self.assertEqual(["refineZ"], [h["id"] for h in json.loads(read(JSON))["steps"][0]["holes"]])
        self.run_with([self.GOAL], [], args=["--check"])

    def test_check_refuses_a_stale_file(self):
        self.refused([self.GOAL], [], args=["--check"])

    def test_sorry_without_a_goal(self):
        self.refused([], [])

    def test_last_step_open(self):
        self.sources("sorry\n", "sorry\n")
        self.refused([self.GOAL], [self.GOAL])

    def test_duplicate_ids(self):
        self.sources("sorry sorry\n", "done\n")
        self.refused([self.GOAL, self.GOAL], [])

    def test_step_file_without_narration(self):
        self.write(f"{fs.STEPS}/Step03.lean", "done\n")
        self.refused([self.GOAL], [], [])

    def test_failed_rename_keeps_the_old_file(self):
        with mock.patch.object(fs.os, "replace", side_effect=OSError("disk")):
            with self.assertRaises(OSError):
                self.run_with([self.GOAL], [])
        self.assertEqual("old", read(JSON))
        self.assertEqual([], glob.glob(f"{fs.DOC}/*.tmp"))

    def test_lean_error(self):
        bad = mock.Mock(returncode=1, stdout='{"errors": ["e"]}', stderr="")
        with mock.patch.object(fs.subprocess, "run", return_value=bad):
            with self.assertRaises(SystemExit):
                fs.main([])
        self.assertEqual("old", read(JSON))


if __name__ == "__main__":
    unittest.main()
