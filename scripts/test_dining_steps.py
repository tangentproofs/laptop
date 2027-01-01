#!/usr/bin/env python3
"""Tests for the dining philosophers steps. No Lean and no network:

    python3 scripts/test_dining_steps.py

`python3 scripts/dining_steps.py --check` is the check against the interpreter and Ampheck.
"""
import glob, json, os, re, tempfile, unittest
from unittest import mock

import dining_steps as ds

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Committed(unittest.TestCase):
    """The committed files agree with each other."""

    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(ROOT)
        self.data = json.loads(ds.read(ds.JSON))
        self.steps = self.data["steps"]
        self.notes = json.loads(ds.read(f"{ds.DOC}/narration.json"))

    def test_programs_runs_and_narration_are_current(self):
        self.assertEqual([s["file"] for s in self.steps], sorted(glob.glob(f"{ds.DOC}/aptop/*.aptop")))
        for m, s in zip(self.notes["steps"], self.steps, strict=True):
            self.assertEqual(ds.read(s["file"]), s["code"], s["id"])
            self.assertEqual(ds.read(s["file"].replace(".aptop", ".run")), s["run"], s["id"])
            self.assertEqual([f"$ interp {a} {s['id']}.aptop" for a in m["runs"]],
                             re.findall(r"^\$.*", s["run"], re.M), s["id"])
            for k in ("title", "slides", "dur", "narration", "refinement"):
                self.assertEqual(m[k], s[k], s["id"])
        self.assertEqual(self.data["lean_toolchain"], ds.read("lean-toolchain").strip())

    def test_no_locks(self):
        for s in self.steps:
            self.assertNotRegex(s["code"], r"(?i)mutex|semaphore|lock|await|[!?]", s["id"])

    def test_slides_in_order(self):
        at = 48
        for s in self.steps:
            a, b = s["slides"]
            self.assertTrue(a <= b and at - 1 <= a <= at + 1, s["id"])
            at = max(at, b)
        self.assertEqual(65, at)

    def test_obligations_open_once_and_close_with_a_calculation(self):
        now = []
        for s in self.steps:
            d = s["diff"]
            now = [g for g in now + d["goals_opened"] if g not in d["goals_closed"]]
            self.assertEqual(now, [g["id"] for g in s["goals"]], s["id"])
            closed = [c["id"] for c in s["calculations"] if "closes" in c]
            self.assertEqual(d["goals_closed"], closed, s["id"])
        self.assertEqual([], now)

    def test_calculations_are_what_the_script_writes(self):
        files = {c["file"]: c for s in self.steps for c in s["calculations"]}
        self.assertEqual(sorted(files), sorted(glob.glob(f"{ds.DOC}/ampheck/*.calc")))
        lean = ds.read("Aptop/Examples/Dining/Calc.lean")
        for path, c in files.items():
            self.assertEqual(ds.read(path), c["text"])
            self.assertEqual(c["text"].count("theorem "), len(c["verdict"]))
            if c["id"] in ds.RULES:
                self.assertEqual(ds.rule_file(c["id"], *ds.RULES[c["id"]][3]), c["text"])
            elif c["id"] == "deadlock":
                self.assertEqual(ds.deadlock_file(), c["text"])
                self.assertTrue(c["text"].endswith("\n=   ⊤\n"))
            # Lean proves each one again.
            self.assertIn(f'"../../../{path}"', lean)

    def test_storyboard_is_current(self):
        counts = ds.read(f"{ds.DOC}/ampheck/sweep.txt")
        self.assertEqual(ds.storyboard(self.data, ds.read(f"{ds.DOC}/storyboard-notes.md"), counts),
                         ds.read(f"{ds.DOC}/storyboard.md"))


class Calculations(unittest.TestCase):
    def test_final_values(self):
        # `eat 0` sees chopstick 1 as the action before it leaves it.
        self.assertIn("chopstick0 ∧ ⊤", ds.final_values([("up", 1), ("eat", 0)])["meals0"])
        self.assertIn("chopstick0 ∧ chopstick1", ds.final_values([("eat", 0), ("up", 1)])["meals0"])
        # The last assignment to a variable wins.
        self.assertEqual({"chopstick1": "⊥"}, ds.final_values([("up", 1), ("down", 1)]))

    def test_the_conditions_are_those_of_the_slides(self):
        def pairs(rule):
            return {(i, j) for i in range(5) for j in range(5) if ds.RULES[rule][2](i, j)}
        self.assertNotIn((0, 1), pairs("eat-up"))
        self.assertIn((0, 4), pairs("eat-up"))
        self.assertEqual(pairs("eat-up"), pairs("eat-down"))
        self.assertEqual({(i, j) for i in range(5) for j in range(5) if (i - j) % 5 in (2, 3)}, pairs("eat-eat"))
        self.assertEqual({(i, j) for i in range(5) for j in range(5) if i != j}, pairs("up-up"))
        self.assertEqual(25, len(pairs("think-eat")))

    def test_a_pair_that_a_rule_does_not_allow(self):
        for rule, i, j in (("eat-up", 0, 1), ("up-down", 1, 1), ("eat-down", 0, 0)):
            with self.assertRaises(SystemExit):
                ds.rule_file(rule, i, j)


class Script(unittest.TestCase):
    """The script refuses a wrong run or calculation, and then keeps the old files."""

    A, B = "chopstick = [⊥], thoughts = [1], meals = [0], time = 2\n", "chopstick = [⊤], thoughts = [1], meals = [0], time = 1\n"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        os.makedirs(f"{ds.DOC}/aptop")
        self.write("lean-toolchain", "x\n")
        self.write(ds.JSON, "old")
        self.write(f"{ds.DOC}/storyboard-notes.md", "<!-- steps -->\n<!-- counts -->\n")
        self.write(f"{ds.DOC}/aptop/s01.aptop", "defs\n\nup(0)\n")
        self.meta(runs=["--timed"])

    def write(self, path, text):
        with open(path, "w") as f:
            f.write(text)

    def meta(self, **k):
        every = [*ds.RULES, "deadlock"]
        step = {"title": "t", "slides": [1, 1], "dur": 1, "refinement": {}, "narration": "n",
                "opens": every, "closes": every, **k}
        self.write(f"{ds.DOC}/narration.json", json.dumps(
            {"rules": {r: {"text": r, "when": ""} for r in every}, "steps": [step]}))

    def go(self, *runs, args=(), ampheck=None):
        """Run the script, with these answers of the interpreter, and an Ampheck that knows the truth."""
        with mock.patch.object(ds, "interp", side_effect=[r if isinstance(r, tuple) else (r, False) for r in runs]), \
                mock.patch.object(ds, "check_text", side_effect=ampheck or self.truth), mock.patch("builtins.print"):
            ds.main(list(args))

    @staticmethod
    def truth(text):
        """Accept a file when each theorem ends at the line that it states."""
        out = {}
        for part in text.split("theorem ")[1:]:
            head, *lines = part.strip().splitlines()
            if not head.endswith(f"≡ ({lines[-1][1:].strip()})"):
                return None
            out[head.split(":")[0]] = "1 steps, 1 checked by law"
        return out

    def refused(self, *runs, **k):
        with self.assertRaises(SystemExit) as e:
            self.go(*runs, **k)
        self.assertTrue(e.exception.code)
        self.assertEqual("old", ds.read(ds.JSON))
        self.assertEqual([], glob.glob(f"{ds.DOC}/**/*.tmp", recursive=True))
        return e.exception.code

    def test_writes_then_check_passes(self):
        self.write(f"{ds.DOC}/aptop/s09.run", "left from before")
        self.go(self.A)
        self.assertFalse(os.path.exists(f"{ds.DOC}/aptop/s09.run"))
        self.go(self.A, args=["--check"])
        with self.assertRaises(SystemExit):
            self.go(self.B, args=["--check"])

    def test_check_refuses_a_stale_file(self):
        self.assertIn("without --check", self.refused(self.A, args=["--check"]))

    def test_wrong_time(self):
        self.meta(runs=["--timed"], times=[1])
        self.assertIn("times", self.refused(self.A))

    def test_runs_that_must_agree(self):
        self.meta(runs=["1", "2"], same=True)
        self.assertIn("do not agree", self.refused(self.A, self.B))
        self.meta(runs=["1", "2", "3", "4"], same=2)
        self.assertIn("runs 3 to 4", self.refused(self.A, self.A, self.B, self.A))

    def test_refusals_must_be_expected(self):
        no = ("interp: both processes of a || assign chopstick 1\n", True)
        self.assertIn("were refused", self.refused(no))
        self.meta(runs=["1"], refused=[1])
        self.assertIn("were refused", self.refused(self.A))

    def test_obligation_left_open(self):
        self.meta(runs=["1"], closes=[])
        self.assertIn("still has open", self.refused(self.A))

    def test_ampheck_refuses_or_accepts_everything(self):
        self.assertIn("refused", self.refused(self.A, ampheck=lambda text: None))
        everything = lambda text: {n: "" for n in re.findall(r"theorem (.*?):", text)}
        self.assertIn("accepted a wrong", self.refused(self.A, ampheck=everything))

    def test_interpreter_error_is_not_a_refusal(self):
        for out, err, code in (("", "interp: no poststate\n", 2), ("x", "interp: expected ')'\n", 1)):
            with mock.patch.object(ds.subprocess, "run", return_value=mock.Mock(returncode=code, stdout=out, stderr=err)):
                with self.assertRaises(SystemExit):
                    ds.interp([], "s01.aptop")

    def test_failed_rename_keeps_the_old_file(self):
        with mock.patch.object(ds.os, "replace", side_effect=OSError("disk")):
            with self.assertRaises(OSError):
                self.go(self.A)
        self.assertEqual("old", ds.read(ds.JSON))
        self.assertEqual([], glob.glob(f"{ds.DOC}/**/*.tmp", recursive=True))


if __name__ == "__main__":
    unittest.main()
