#!/usr/bin/env python3
"""Tests for the fast exponentiation steps. No Lean, no interpreter and no network:

    python3 scripts/test_fastexp_steps.py

`python3 scripts/fastexp_steps.py --check` is the check against Lean and the interpreter.
"""
import contextlib, glob, io, json, os, re, tempfile, unittest
from unittest import mock

import fastexp_steps as fs
import hehner

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
JSON = fs.JSON


def read(path):
    with open(path) as f:
        return f.read()


def transcript(run):
    """The (arguments, output line) pairs of a transcript."""
    lines = run.split("\n")
    return [(c.split()[2:-1], out) for c, out in zip(lines[::2], lines[1::2])]


class Committed(unittest.TestCase):
    """The committed files agree with each other."""

    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(ROOT)
        self.data = json.loads(read(JSON))
        self.steps = self.data["steps"]

    def test_rebuilt_from_the_stored_lean_text_and_runs(self):
        """Programs, obligations, narration and ids: all follow from the sources in the repo."""
        def extract(path):
            s = next(s for s in self.steps if s["lean_file"] == path)
            found = [g["lean"] for g in s["holes"] + s["goals"]]
            return sorted(found, key=lambda g: (g["line"], g["col"]))

        def run_step(name, text, runs):
            s = next(s for s in self.steps if s["file"].endswith(name))
            self.assertEqual(runs, [a for a, _ in transcript(s["run"])], name)
            return s["run"]

        with mock.patch.object(fs, "extract", extract), mock.patch.object(fs, "run_step", run_step), \
                mock.patch("builtins.print"):
            out = fs.build()
        for path, text in out.items():
            self.assertEqual(text, read(path), path)
        self.assertEqual(set(glob.glob(f"{fs.APTOP}/s*")), set(out) - {JSON})

    def test_every_sorry_has_one_item_at_its_place(self):
        for s in self.steps:
            want = [(n, m.start()) for n, line in enumerate(read(s["lean_file"]).split("\n"), 1)
                    for m in re.finditer(r"\bsorry\b", line)]
            got = sorted((g["lean"]["line"], g["lean"]["col"]) for g in s["holes"] + s["goals"])
            self.assertEqual(want, got, s["id"])

    def test_items_point_at_their_refinement(self):
        for s in self.steps:
            code = s["code"].split("\n")
            for h in s["holes"]:
                self.assertIn(hehner.OPEN, code[h["line"] - 1], h["id"])
                self.assertIn(h["spec"], code[h["line"] - 2], h["id"])
            for g in s["goals"]:
                self.assertRegex(code[g["line"] - 1], r"^\w+ ⇐ ", g["id"])
                self.assertNotIn(hehner.OPEN, code[g["line"] - 1], g["id"])

    def test_no_lean_on_the_screen(self):
        for s in self.steps:
            shown = [s["narration"], s["code"], s["run"], *s["refinement"].values()]
            for g in s["holes"] + s["goals"]:
                shown += [g["text"], *g.get("hyps", []), g.get("target", "")]
            for text in shown:
                self.assertNotRegex(text, r"Lean|sorry|⊢|\bs'?\.|Spec|assign|fun |Even |Odd |Nat|↑|<= |\*", s["id"])

    def test_each_run_gives_the_power_and_the_time(self):
        for s in self.steps:
            runs = transcript(s["run"])
            self.assertTrue(runs, s["id"])
            for args, line in runs:
                fs.check_run(s["id"], args, line)
            self.assertEqual("t:= t+1" in s["code"], " t = " in s["run"] or "times" in s["run"], s["id"])

    def test_the_time_table_of_slide_52(self):
        s = self.steps[28]
        got = fs.values(transcript(s["run"])[0][1])
        self.assertEqual("[0; 0; 1; 1; 2; 2; 2; 2; 3; 3; 3; 3; 3; 3; 3; 3; 4; 4; 4]", got["times"])
        self.assertEqual("⊤", got["agrees"])

    def test_only_an_open_step_uses_the_power_operator(self):
        for s in self.steps:
            programs = re.sub("--.*", "", s["code"])
            if s["id"] == "s29":
                programs = programs.split("times:=")[0]
            self.assertEqual(bool(s["holes"]), "^" in programs, s["id"])

    def test_last_step_is_complete(self):
        last = self.steps[-1]
        self.assertNotIn("sorry", read(last["lean_file"]))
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

    def test_the_short_refinement_is_one_of_the_step(self):
        """The hand-written `refinement` is a refinement that the step's Lean file states."""
        special = {"s01", "s26", "s29", "s30", "s31", "s34"}
        for s in self.steps:
            source = read(s["lean_file"])
            defs = hehner.definitions(*map(read, fs.DEFS), source)
            stated = [(hehner.show(a, defs), hehner.show(b, defs).replace(" fi", ""))
                      for _, a, b in hehner.refinements(source, defs) if b]
            pair = (s["refinement"]["lhs"], s["refinement"]["rhs"])
            self.assertEqual(s["id"] not in special, pair in stated, s["id"])

    def test_storyboard_shows_the_same_step(self):
        text = read(f"{fs.DOC}/storyboard.md")
        for s in self.steps:
            part = re.search(rf"### {s['id']}: .*?(?=\n##|\Z)", text, re.S)[0]
            self.assertIn(f"{s['dur']} s)", part.split("\n")[0])
            items = s["holes"] + s["goals"]
            for g in items:
                self.assertIn(g["text"], part, s["id"])
            self.assertEqual(len(items), part.count("\n- To "), s["id"])
            self.assertIn(s["run"].strip().split("\n")[1], part, s["id"])
        self.assertIn(f"Length: {sum(s['dur'] for s in self.steps)} seconds", text)


class Translate(unittest.TestCase):
    """Lean text in Hehner's notation: right, or refused."""

    def setUp(self):
        self.defs = hehner.definitions(*(read(os.path.join(ROOT, p)) for p in fs.DEFS))

    def fact(self, text):
        return hehner.fact(text, self.defs)

    def test_facts(self):
        for lean, want in {
            "s'.z = 1 * s.x ^ s.y": "z′ = 1×x^y",
            "0 < s.y / 2": "y/2>0",
            "2 ≤ s.y": "y≥2",
            "¬s.y - 1 = 0": "y-1⧧0",
            "¬Even s.y": "¬even y",
            "Even (s.y - 1)": "even (y-1)",
            "s'.z = s.z * (s.x * s.x) ^ (s.y / 2)": "z′ = z×(x×x)^(y/2)",
            "s'.t ≤ s.t + 1 + ↑(Nat.log 2 (s.y / 2))": "t′ ≤ t+1+floor (log (y/2))",
            "ok s s'": "ok",
            "PosP s s'": "y>0 ⇒ z′ = z×x^y",
            "T s s'": "if y=0 then t′ = t else t′ ≤ t+floor (log y) fi",
        }.items():
            self.assertEqual(want, self.fact(lean))

    def test_a_changed_state_is_substituted(self):
        self.assertEqual(
            "y/2>0 ⇒ z′ = z×(x×x)^(y/2)",
            self.fact("PosP { x := s.x * s.x, z := s.z, y := s.y / 2, t := s.t } s'"))

    def test_parentheses_stay_where_they_matter(self):
        for lean, want in {
            "s'.z = s.z * (s.x * s.y)": "z′ = z×(x×y)",
            "s'.z = s.z - (s.x - s.y)": "z′ = z-(x-y)",
            "s'.z = (s.z - s.x) - s.y": "z′ = z-x-y",
            "s'.z = (s.x ^ s.y) ^ s.y": "z′ = (x^y)^y",
            "s'.z = (s.x + s.y) * s.y": "z′ = (x+y)×y",
        }.items():
            self.assertEqual(want, self.fact(lean))

    def test_unknown_text_is_refused(self):
        for lean in ("s.y ∣ 2", "Nat.log 3 s.y = 1", "Prime s.y", "s.y = 0 s.y", "s.w = 0", "(s.y = 0",
                     "PosP { x := s.x } s'", "ok { x := s.x, z := s.z, y := s.y, t := s.t } s'", ""):
            with self.assertRaises(hehner.Unread, msg=lean):
                self.fact(lean)

    def test_an_obligation_keeps_every_fact(self):
        facts, target, text = hehner.obligation(
            ["s : ES", "s' : ES", "he : Even s.y", "h : EvenP s s'"], "P s s'", self.defs)
        self.assertEqual(["even y", "even y ⇒ z′ = z×x^y"], facts)
        self.assertEqual("  even y\n∧ (even y ⇒ z′ = z×x^y)\n⇒ z′ = z×x^y", text)
        with self.assertRaises(hehner.Unread):
            hehner.obligation(["n : ℕ"], "P s s'", self.defs)

    def test_a_refinement_that_cannot_be_read_is_refused(self):
        for source in ("def a : Refinement P where\n  proof := x\n", "theorem a : 0 < s.y := x\n"):
            with self.assertRaises(hehner.Unread):
                hehner.refinements(source, self.defs)

    def test_two_refinements_of_one_name_are_refused(self):
        source = "def a : Refinement P := by sorry\ndef b : Refinement P := by sorry\n"
        with self.assertRaises(hehner.Unread):
            hehner.program(hehner.refinements(source, self.defs), self.defs)


class Runs(unittest.TestCase):
    """The script does not keep a run that failed or is wrong."""

    def refused(self, f, *args):
        with self.assertRaises(SystemExit) as e:
            f(*args)
        self.assertTrue(e.exception.code)

    def test_wrong_answer(self):
        fs.check_run("s", ["--x=1.5", "--y=2"], "x = 1.500000, y = 0, z = 2.250000\n")
        self.refused(fs.check_run, "s", ["--x=1.5", "--y=2"], "x = 1.500000, y = 0, z = 2.250001\n")

    def test_wrong_time(self):
        fs.check_run("s", ["--x=2", "--y=3"], "z = 8, t = 1\n")
        self.refused(fs.check_run, "s", ["--x=2", "--y=3"], "z = 8, t = 2\n")
        self.refused(fs.check_run, "s", ["--m=9"], "times = [0], agrees = ⊥\n")

    def test_the_clock_must_agree_with_t(self):
        with mock.patch.object(fs, "interp", side_effect=["z = 8, t = 1\n", "z = 8, time = 2\n"]), \
                mock.patch.object(fs, "RUNS", [["--x=2", "--y=3"]]):
            self.refused(fs.run_step, "s", "t:= t+1", fs.RUNS)

    def test_no_interpreter_or_an_error_from_it(self):
        with mock.patch.object(fs, "INTERP", "/no/such/interp"):
            self.refused(fs.interp, [], "s", "ok")
        for bad in (mock.Mock(returncode=2, stdout="", stderr=""), mock.Mock(returncode=0, stdout="x", stderr="w")):
            with mock.patch.object(fs.subprocess, "run", return_value=bad):
                self.refused(fs.interp, [], "s", "ok")


class Script(unittest.TestCase):
    """The script refuses bad input and then keeps the old files."""

    GOAL = {"decl": "A.refineZ", "line": 1, "col": 32, "hyps": [], "target": "Refinement Z",
            "text": "⊢ Refinement Z"}
    OPEN = "def refineZ : Refinement Z := by sorry\n"
    DONE = "def refineZ : Refinement Z where\n  body := assignZ (fun _ => 1) ;; Z\n  proof := x\n"

    def setUp(self):
        defs = [read(os.path.join(ROOT, p)) for p in fs.DEFS]
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        for path in [fs.APTOP, fs.STEPS, "Aptop/ProgramTheory"]:
            os.makedirs(path)
        for path, text in zip(fs.DEFS, defs):
            self.write(path, text)
        self.write("lean-toolchain", "x\n")
        self.write(JSON, "old")
        self.sources(self.OPEN, self.DONE)

    def write(self, path, text):
        with open(path, "w") as f:
            f.write(text)

    def sources(self, *codes):
        m = {"slides": [1, 1], "title": "t", "dur": 1, "refinement": {}, "narration": "n"}
        self.write(f"{fs.DOC}/narration.json", json.dumps([m] * len(codes)))
        for n, c in enumerate(codes, 1):
            self.write(f"{fs.STEPS}/Step{n:02d}.lean", c)

    def run_with(self, *found, args=()):
        with mock.patch.object(fs, "extract", side_effect=list(found)), \
                mock.patch.object(fs, "run_step", return_value="$ interp s\nz = 1\n"), \
                contextlib.redirect_stdout(io.StringIO()):
            fs.main(list(args))

    def refused(self, *found, args=()):
        with self.assertRaises(SystemExit) as e:
            self.run_with(*found, args=args)
        self.assertTrue(e.exception.code)
        self.assertEqual("old", read(JSON))
        self.assertEqual([], glob.glob(f"{fs.DOC}/**/*.tmp", recursive=True))

    def test_writes_then_check_passes(self):
        self.write(f"{fs.APTOP}/s09.aptop", "from an older version")
        self.run_with([self.GOAL], [])
        self.assertEqual(["refineZ"], [h["id"] for h in json.loads(read(JSON))["steps"][0]["holes"]])
        self.assertEqual(["s01.aptop", "s01.run", "s02.aptop", "s02.run"], sorted(os.listdir(fs.APTOP)))
        self.run_with([self.GOAL], [], args=["--check"])
        for path in (f"{fs.APTOP}/s01.run", f"{fs.APTOP}/s02.aptop"):
            old = read(path)
            self.write(path, "changed")
            with self.assertRaises(SystemExit):
                self.run_with([self.GOAL], [], args=["--check"])
            self.write(path, old)

    def test_check_refuses_a_stale_file(self):
        self.refused([self.GOAL], [], args=["--check"])
        self.assertEqual([], os.listdir(fs.APTOP))

    def test_sorry_without_a_goal(self):
        self.refused([], [])

    def test_last_step_open(self):
        self.sources(self.OPEN, self.OPEN)
        self.refused([self.GOAL], [self.GOAL])

    def test_duplicate_ids(self):
        proof = {**self.GOAL, "target": "Z ⇐ Z"}
        self.sources(self.DONE + "-- sorry sorry\n", self.DONE)
        self.refused([proof, proof], [])

    def test_a_goal_that_cannot_be_translated(self):
        self.sources(self.DONE + "-- sorry\n", self.DONE)
        self.refused([{**self.GOAL, "target": "Prime s.y"}], [])

    def test_an_open_program_and_the_goals_disagree(self):
        # The text has a hole, but what Lean reports is not a hole.
        self.refused([{**self.GOAL, "target": "Z ⇐ Z"}], [])

    def test_step_file_without_narration(self):
        self.write(f"{fs.STEPS}/Step03.lean", self.DONE)
        self.refused([self.GOAL], [], [])

    def test_failed_rename_keeps_the_old_file(self):
        with mock.patch.object(fs.os, "replace", side_effect=OSError("disk")):
            with self.assertRaises(OSError):
                self.run_with([self.GOAL], [])
        self.assertEqual("old", read(JSON))
        self.assertEqual([], glob.glob(f"{fs.DOC}/**/*.tmp", recursive=True))

    def test_lean_error(self):
        bad = mock.Mock(returncode=1, stdout='{"errors": ["e"]}', stderr="")
        with mock.patch.object(fs.subprocess, "run", return_value=bad):
            with self.assertRaises(SystemExit):
                fs.main([])
        self.assertEqual("old", read(JSON))


if __name__ == "__main__":
    unittest.main()
