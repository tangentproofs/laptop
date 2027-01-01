#!/usr/bin/env python3
"""Tests for the fast exponentiation steps. No Lean, no interpreter and no network:

    python3 scripts/test_fastexp_steps.py

`python3 scripts/fastexp_steps.py --check` is the check against Lean and the interpreter.
"""
import contextlib, glob, io, json, os, re, tempfile, unittest
from unittest import mock

import calculations
import fastexp_steps as fs
import hehner

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
JSON = fs.JSON


def read(path):
    with open(path) as f:
        return f.read()


def checked(path):
    """The answer of Ampheck when each step is checked by a law."""
    _, calcs = calculations.parse(path, read(path))
    return "".join(f"{c.name}: S — {c.steps} steps, {c.steps} checked by law\n" for c in calcs)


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
            found = [x for g in s["holes"] + s["goals"] for x in g["lean"]]
            return sorted(found, key=lambda g: (g["line"], g["col"]))

        def run_step(name, text, runs):
            s = next(s for s in self.steps if s["file"].endswith(name))
            self.assertEqual(runs, [a for a, _ in transcript(s["run"])], name)
            return s["run"]

        def b4_step(name, text):
            return read(f"{fs.APTOP}/s34.b4"), self.steps[34]["run"]

        def b4_run(name, text):
            self.assertEqual(self.steps[33]["code"], text)
            self.assertEqual(fs.B4_RUNS, [a[1:] for a, _ in transcript(self.steps[35]["run"])])
            return self.steps[35]["run"]

        with mock.patch.multiple(fs, extract=extract, run_step=run_step, ampheck=checked, b4_step=b4_step,
                                 b4_run=b4_run), mock.patch("builtins.print"):
            out = fs.build()
        for path, text in out.items():
            self.assertEqual(text, read(path), path)
        self.assertEqual(set(glob.glob(f"{fs.APTOP}/s*")), set(out) - {JSON})

    def test_every_sorry_has_one_item_at_its_place(self):
        for s in self.steps[:34]:
            want = [(n, m.start()) for n, line in enumerate(read(s["lean_file"]).split("\n"), 1)
                    for m in re.finditer(r"\bsorry\b", line)]
            got = sorted((x["line"], x["col"]) for g in s["holes"] + s["goals"] for x in g["lean"])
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
                shown.append(g["text"])
            shown += [p["text"] for p in s["proofs"]]
            for text in shown:
                self.assertNotRegex(text, r"Lean|sorry|⊢|\bs'?\.|Spec|assign[XYZ]|fun |Even |Odd |Nat|↑|<= |\*", s["id"])

    def test_each_run_gives_the_power_and_the_time(self):
        for s in self.steps:
            runs = transcript(s["run"])
            self.assertTrue(runs, s["id"])
            if s["id"] == "s35":
                self.assertEqual("# 242 bytes", runs[0][1])
                continue
            runs = [([a for a in args if a != "--b4"], line) for args, line in runs]
            for args, line in runs:
                fs.check_run(s["id"], args, line)
            timed = "t:= t+1" in s["code"] or "@t li $1 ad !t" in s["code"]
            self.assertEqual(timed, " t = " in s["run"] or "times" in s["run"], s["id"])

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
        last = self.steps[33]
        self.assertNotIn("sorry", read(last["lean_file"]))
        self.assertEqual([], last["holes"] + last["goals"])

    def test_slides_in_order(self):
        at = 1
        self.assertEqual([[87, 87]] * 2, [s["slides"] for s in self.steps[34:]])
        for s in self.steps[:34]:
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
        for s in self.steps[:34]:
            source = read(s["lean_file"])
            defs = hehner.definitions(*map(read, fs.DEFS), source)
            stated = [(hehner.show(a, defs), hehner.show(b, defs).replace(" fi", ""))
                      for _, a, b in hehner.refinements(source, defs) if b]
            pair = (s["refinement"]["lhs"], s["refinement"]["rhs"])
            self.assertEqual(s["id"] not in special, pair in stated, s["id"])

    def test_each_goal_is_the_start_of_the_proof_that_closes_it(self):
        left = {}
        for s in self.steps:
            proved = {p["statement"]: p for p in s["proofs"]}
            for i in s["diff"]["goals_closed"]:
                g = left.pop(i)
                self.assertTrue(proved[g["statement"]]["text"].startswith(g["text"]), i)
            for g in s["goals"]:
                old = left.get(g["id"])
                if old:
                    self.assertTrue(g["text"].startswith(old["text"]), g["id"])
                left[g["id"]] = g
        self.assertEqual({}, left)

    def test_each_refinement_of_the_final_programs_has_a_calculation_in_the_video(self):
        """All six for the result (s28), for the time (s33) and for both (s34), and none only used by name."""
        seen = {calculations.same(p["statement"]) for s in self.steps for p in s["proofs"]}
        for n in (27, 32, 33):
            rules = [l for l in self.steps[n]["code"].split("\n") if " ⇐ " in l and not l.startswith("--")]
            self.assertEqual(6, len(rules))
            for l in rules:
                self.assertIn(calculations.same(l), seen)
        shown = [p["calculation"] for s in self.steps for p in s["proofs"]]
        self.assertEqual(len(shown), len(set(shown)))
        self.assertEqual(sorted(shown), sorted(c.name for p in fs.CALCS for c in calculations.parse(p, read(p))[1]))

    def test_the_b4_code_calls_each_refinement_by_its_name(self):
        code = self.steps[34]["code"]
        self.assertEqual(code, read(f"{fs.APTOP}/s34.b4"))
        for name in re.findall(r"^(\w+) ⇐ ", self.steps[33]["code"], re.M):
            self.assertIn(f"\n:_{name}\n", code)

    def test_storyboard_shows_the_same_step(self):
        text = read(f"{fs.DOC}/storyboard.md")
        for s in self.steps:
            part = re.search(rf"### {s['id']}: .*?(?=\n##|\Z)", text, re.S)[0]
            self.assertIn(f"{s['dur']} s)", part.split("\n")[0])
            items = s["holes"] + s["goals"]
            for g in items:
                self.assertIn(g["text"], part, s["id"])
            self.assertEqual(len(items), part.count("\n- To "), s["id"])
            for p in s["proofs"]:
                self.assertIn(p["text"], part, s["id"])
            self.assertEqual(len(s["proofs"]), part.count("\n- Proved"), s["id"])
            self.assertIn(s["run"].strip().split("\n")[1], part, s["id"])
        self.assertIn(f"Length: {sum(s['dur'] for s in self.steps)} seconds", text)


class Translate(unittest.TestCase):
    """Lean text in Hehner's notation: right, or refused."""

    def setUp(self):
        self.defs = hehner.definitions(*(read(os.path.join(ROOT, p)) for p in fs.DEFS))

    def fact(self, text):
        return hehner.show(hehner.Reader(text, self.defs).all(), self.defs)

    def test_facts(self):
        for lean, want in {
            "s'.z = 1 * s.x ^ s.y": "z′ = 1×x^y",
            "0 < s.y / 2": "y/2>0",
            "2 ≤ s.y": "y≥2",
            "T": "Time",
            "¬s.y - 1 = 0": "y-1⧧0",
            "¬Even s.y": "¬even y",
            "Even (s.y - 1)": "even (y-1)",
            "s'.z = s.z * (s.x * s.x) ^ (s.y / 2)": "z′ = z×(x×x)^(y/2)",
            "s'.t ≤ s.t + 1 + ↑(Nat.log 2 (s.y / 2))": "t′ ≤ t+1+log (y/2)",
            "ok s s'": "ok",
        }.items():
            self.assertEqual(want, self.fact(lean))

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
        fs.check_run("s", ["--x=1.5", "--y=2"], "x = 3/2, y = 0, z = 9/4\n")
        self.refused(fs.check_run, "s", ["--x=1.5", "--y=2"], "x = 3/2, y = 0, z = 2250001/1000000\n")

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


    def test_b4_must_agree_with_the_interpreter(self):
        with mock.patch.object(fs, "B4_RUNS", [["--x=2", "--y=3"]]):
            with mock.patch.object(fs, "interp", side_effect=["x = 4, z = 8, time = 0\n", "x = 4, z = 8\n"]):
                self.assertIn("--b4 --x=2", fs.b4_run("s", ""))
            with mock.patch.object(fs, "interp", side_effect=["x = 2, z = 8, time = 0\n", "x = 4, z = 8\n"]):
                self.refused(fs.b4_run, "s", "")

    def test_the_b4_code_must_be_the_same_for_each_run(self):
        with mock.patch.object(fs, "interp", side_effect=lambda args, *_: f"# 1 bytes\n{args[1]}\n"):
            self.refused(fs.b4_step, "s", "")

    def test_ampheck_fails_or_is_not_there(self):
        with mock.patch.object(fs, "AMPHECK", "/no/such/ampheck"):
            self.refused(fs.ampheck, "f")
        with mock.patch.object(fs.subprocess, "run", return_value=mock.Mock(returncode=1, stdout="", stderr="")):
            self.refused(fs.ampheck, "f")


class Calculations(unittest.TestCase):
    """A calculation is shown only when Ampheck checked it, and for the refinement that it proves."""

    TEXT = ("# note\nspec P = y > 0\n\nrefine P ⟸ y:= y–1. P\n    P ⟸ y:= y–1. P    law one, helper\n"
            "=   P ⇐ P         reflexive\n=   ⊤\n\ntheorem helper: P ⇐ y = 0 ∧ ok\n"
            "    P ⇐ y = 0 ∧ ok    base\n=   ⊤\n")
    SAID = "P refinement 1: S — 2 steps, 2 checked by law\nhelper: S — 1 steps, 1 checked by law\n"

    def book(self, text=TEXT, said=SAID):
        return calculations.Book([("f", text, said)])

    def test_found_by_statement_whatever_the_spaces(self):
        c = self.book().find("P ⇐ y:= y-1. P")
        self.assertEqual(("P refinement 1", 2), (c.name, c.steps))
        self.assertEqual("    P ⟸ y:= y–1. P", c.text(1))
        self.assertEqual("    P ⟸ y:= y–1. P    law one, helper\n=   P ⇐ P", c.text(2))
        for n in (0, 3):
            with self.assertRaises(calculations.Unproved):
                c.text(n)
        with self.assertRaises(calculations.Unproved):
            self.book().find("P ⇐ y:= y-2. P")

    def test_each_claim_is_what_its_calculation_proves(self):
        # `=` binds more tightly than `∧`: `A = B ∧ C` is `(A = B) ∧ C`. So a claim that joins
        # the first line to the last needs the wide `≡`, unless both are plain operands.
        wide = {"=": "≡", "⇒": "⟹", "⇐": "⟸"}
        def refuses(first, sign, last, claim):
            bare = lambda text: re.sub(r"[()\s]", "", text)
            if last == "⊤" and bare(claim) == bare(first):
                return False
            tight = not re.search("[∧∨⇒⇐⟸.]", first + last)
            return bare(claim) not in [bare(first + s + last) for s in [wide[sign]] + [sign] * tight]
        self.assertTrue(refuses("A", "=", "B ∧ C", "A = B ∧ C"))
        self.assertFalse(refuses("A", "=", "B ∧ C", "A ≡ B ∧ C"))
        for path in [*fs.CALCS, "Ampheck/Proofs/parts.calc"]:
            for c in calculations.parse(path, read(path))[1]:
                lines = [re.split(r"\s{2,}", l[4:])[0] for l in c.lines]
                signs = {l[0] for l in c.lines[1:]} - {"="} or {"="}
                self.assertEqual(len(signs), 1, c.name)
                self.assertFalse(refuses(lines[0], signs.pop(), lines[-1], c.statement), c.name)

    def test_what_a_calculation_uses(self):
        b = self.book()
        self.assertEqual(["helper"], [c.name for c in b.uses(b.find("P ⇐ y:= y-1. P"))])

    def test_an_answer_that_is_not_all_by_law_is_refused(self):
        for said in (self.SAID.replace("2 checked by law", "1 checked by law, 1 left to Lean"), "",
                     self.SAID.split("\n")[0], self.SAID.replace("2 steps, 2", "1 steps, 1"),
                     self.SAID + "other: S — 1 steps, 1 checked by law\n"):
            with self.assertRaises(calculations.Unproved, msg=said):
                self.book(said=said)

    def test_two_calculations_of_one_statement_are_refused(self):
        with self.assertRaises(calculations.Unproved):
            self.book(self.TEXT.replace("P ⇐ y = 0 ∧ ok\n    P", "P ⇐ y:= y–1. P\n    P"))

    def test_a_name_with_another_meaning_is_refused(self):
        self.book().agree("-- P is  y>0\nP ⇐ ok")
        for code in ("-- P is  y≥0\n", "-- Q is  y>0\n"):
            with self.assertRaises(calculations.Unproved):
                self.book().agree(code)

    def test_the_cases_of_a_refinement(self):
        line = "P ⇐ if y=0 then ok else Q fi"
        self.assertEqual("P ⇐ y=0 ∧ ok", calculations.statement(line, "zero"))
        self.assertEqual("P ⇐ ¬y=0 ∧ Q", calculations.statement(line, "positive"))
        self.assertEqual(line, calculations.statement(line, None))
        with self.assertRaises(calculations.Unproved):
            calculations.statement("P ⇐ ok", "zero")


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
        os.makedirs("Ampheck/Proofs")
        for path in fs.CALCS:
            self.write(path, "")
        self.write(fs.CALCS[0], "spec Z = z′ = x^y\nspec P = z′ = z×x^y\n\nrefine Z ⟸ z:= 1. Z\n    Z    a law\n=   ⊤\n")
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
                mock.patch.object(fs, "ampheck", lambda p: checked(p) if read(p) else "\n"), \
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

    def test_a_refinement_without_a_calculation(self):
        proof = {**self.GOAL, "target": "Z ⇐ Z"}
        self.sources(self.DONE + "-- sorry\n", self.DONE)
        calc = read(fs.CALCS[0])
        for bad in (calc.replace("⟸ z:= 1. Z", "⟸ z:= 2. Z"), calc.replace("spec Z = z′ = x^y", "spec Z = z′ = x")):
            self.write(fs.CALCS[0], bad)
            self.refused([proof], [])
        self.write(fs.CALCS[0], calc)
        self.run_with([proof], [])
        self.assertEqual([["Z refinement 1"]], [[p["calculation"] for p in s["proofs"]]
                                                for s in json.loads(read(JSON))["steps"][1:]])

    def test_lines_for_a_goal_that_is_not_open(self):
        m = json.loads(read(f"{fs.DOC}/narration.json"))
        m[0]["lines"] = {"refineX.proof": 1}
        self.write(f"{fs.DOC}/narration.json", json.dumps(m))
        self.refused([self.GOAL], [])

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
