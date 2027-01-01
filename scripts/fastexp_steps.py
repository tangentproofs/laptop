#!/usr/bin/env python3
"""Build the aPToP programs, their runs and the steps JSON of the fast exponentiation video.

Run from the project root, after `lake build Aptop.Examples.FastExp.Setup interp ampheck`:

    python3 scripts/fastexp_steps.py            # write the files
    python3 scripts/fastexp_steps.py --check    # make them again and compare, write nothing

What comes from where:

* Titles, slide ranges, narration and the short `refinement`: docs/fastexp-video/narration.json.
* The program of a step, aptop/sNN.aptop: the refinements that Aptop/Examples/FastExp/StepNN.lean
  states, translated by scripts/hehner.py. So Lean checks the refinements that the interpreter runs.
* What is open in a step: Lean says which refinements have no proof there (scripts/ExtractGoals.lean).
  The Lean text is kept next to each one, in `lean`.
* What the video shows for it: the calculation of the same refinement in Ampheck/Proofs/*.calc, as far
  as narration.json says (`lines`; 1 if it says nothing). The step that closes it has the whole
  calculation, in `proofs`. The step that joins the result and the time has the calculation of each
  refinement of its program. Ampheck checks each one, and must check every step by a law.
* The transcript of a step, aptop/sNN.run: what the interpreter printed.
* The b4 code at the end, aptop/s34.b4: what `interp --b4-code` prints for the last program.

The script stops, and the old files stay, if Lean finds an error, if a `sorry` has no captured
goal, if some Lean text cannot be translated, if Ampheck does not check a calculation, if a run fails or gives a wrong answer, or if the
last step still has something open.
"""
import glob, json, os, re, subprocess, sys, tempfile
from fractions import Fraction

import calculations
import hehner

DOC = "docs/fastexp-video"
APTOP = f"{DOC}/aptop"
JSON = f"{DOC}/hehner-fast-exp.steps.json"
STEPS = "Aptop/Examples/FastExp"
DEFS = ["Aptop/ProgramTheory/FastExp.lean", f"{STEPS}/Setup.lean"]
INTERP = os.path.abspath(os.environ.get("INTERP_BIN", ".lake/build/bin/interp"))
AMPHECK = os.path.abspath(os.environ.get("AMPHECK_BIN", ".lake/build/bin/ampheck"))
CALCS = ["Ampheck/Proofs/fastexp.calc", "Ampheck/Proofs/fastexp-time.calc", "Ampheck/Proofs/fastexp-both.calc"]
# This step joins the result and the time. It closes no goal of the step before it, but each
# refinement of its program is new, so it shows the calculation of each one.
JOIN = {"s34"}

# The same four runs at each step, so that a viewer can compare the steps.
RUNS = [["--x=2", "--y=10"], ["--x=3", "--y=5"], ["--x=1.5", "--y=4"], ["--x=7", "--y=0"]]
# The b4 code is for whole numbers: with x = 1.5 the compiler makes other code. 2^30 fits in 32 bits.
B4_RUNS = [["--x=2", "--y=10"], ["--x=3", "--y=5"], ["--x=7", "--y=0"], ["--x=2", "--y=30"]]
# A step whose Lean file states no refinement measures the program of the step before it.
TABLE = """-- Run it for each y from 0 to m-1. Keep the first 19 times, and test them all.
times:= []. agrees:= ⊤.
for n:= 0;..m do
  x:= 1. y:= n. t:= 0. Z.
  if n<19 then times:= times+[t] fi.
  agrees:= agrees ∧ (n=0 ∨ t=floor (log n))
od
"""
TABLE_RUNS = [["--m=1000", "--fuel=5000"]]


def read(path):
    with open(path) as f:
        return f.read()


def extract(path):
    env = {**os.environ, "LEAN_NUM_THREADS": "2"}
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/ExtractGoals.lean", path],
                       capture_output=True, text=True, env=env)
    if r.returncode:
        sys.exit(f"{path}: Lean failed ({r.returncode})\n{r.stdout}\n{r.stderr}")
    return json.loads(r.stdout)["goals"]


def interp(args, name, text):
    """Run a program from a scratch folder, and return the line that the interpreter prints."""
    with tempfile.TemporaryDirectory() as tmp:
        with open(f"{tmp}/{name}", "w") as f:
            f.write(text)
        try:
            r = subprocess.run([INTERP, *args, name], cwd=tmp, capture_output=True, text=True, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as e:
            sys.exit(f"{name}: the interpreter did not run: {e}")
    if r.returncode or r.stderr:
        sys.exit(f"{name} {' '.join(args)}: the interpreter failed ({r.returncode})\n{r.stdout}{r.stderr}")
    return r.stdout


def values(line):
    """`x = 2, z = 1024` as a dictionary of texts."""
    return dict(part.split(" = ") for part in line.strip().split(", "))


def check_run(name, args, line):
    """The answer is x^y, and the time is the floor of log y (0 for y=0)."""
    given, got = dict(a[2:].split("=") for a in args), values(line)
    if "m" in given:
        if got["agrees"] != "⊤":
            sys.exit(f"{name}: a time is not the floor of log y")
        return
    x, y = Fraction(given["x"]), int(given["y"])
    if Fraction(got["z"]) != x ** y:
        sys.exit(f"{name}: z = {got['z']}, not {given['x']}^{y}")
    if "t" in got and int(got["t"]) != max(y.bit_length() - 1, 0):
        sys.exit(f"{name}: t = {got['t']} for y = {y}")


def run_step(name, text, runs):
    """The transcript of a step's runs."""
    out = ""
    for args in runs:
        line = interp(args, name, text)
        check_run(name, args, line)
        if "t:= t+1" in text and runs is RUNS:
            # The interpreter's own clock must agree with the variable `t`.
            clock = values(interp(["--timed", *args], name, text.replace("t:= t+1", "tick")))["time"]
            if clock != values(line)["t"]:
                sys.exit(f"{name}: t = {values(line)['t']}, but the clock says {clock}")
        out += f"$ interp {' '.join(args)} {name}\n{line}"
    return out


def ampheck(path):
    """What Ampheck says about a file of calculations."""
    try:
        r = subprocess.run([AMPHECK, f"--check={path}"], capture_output=True, text=True, timeout=300)
    except (OSError, subprocess.TimeoutExpired) as e:
        sys.exit(f"{path}: Ampheck did not run: {e}")
    if r.returncode or r.stderr:
        sys.exit(f"{path}: Ampheck refused it ({r.returncode})\n{r.stdout}{r.stderr}")
    return r.stdout


def b4_step(name, text):
    """The b4 code of a program, and the transcript that shows it."""
    code = {interp(["--b4-code", *args], name, text) for args in B4_RUNS}
    if len(code) != 1:
        sys.exit(f"{name}: the b4 code is not the same for each run")
    size, _, listing = code.pop().partition("\n")
    return listing, f"$ interp --b4-code {' '.join(B4_RUNS[0])} {name}\n{size}\n"


def b4_run(name, text):
    """The transcript of the same program on the b4 machine. The interpreter must agree."""
    out = ""
    for args in B4_RUNS:
        line = interp(["--b4", *args], name, text)
        check_run(name, args, line)
        got, want = values(line), values(interp(args, name, text))
        if any(got.get(k) != v for k, v in want.items()):
            sys.exit(f"{name} {' '.join(args)}: b4 gives {line}, but the interpreter gives {want}")
        out += f"$ interp --b4 {' '.join(args)} {name}\n{line}"
    return out


def lean_step(path, book, visible, program):
    """The program of a step, its runs, and what is open: from Lean and from the calculations."""
    source = read(path)
    lines = source.split("\n")
    found = extract(path)
    if len(found) != len(re.findall(r"\bsorry\b", source)):
        sys.exit(f"{path}: {len(found)} goals captured, but the text has another number of sorrys")
    holes, goals = [], {}
    defs = hehner.definitions(*map(read, DEFS), source)
    refs = hehner.refinements(source, defs)
    if refs:
        program, at = hehner.program(refs, defs)
        code, runs = program, RUNS
    elif program:
        code, at, runs = program + "\n" + TABLE, {}, TABLE_RUNS
    else:
        raise hehner.Unread("the first step has no refinement")
    for g in found:
        decl = g["decl"].split(".")[-1]
        here = {"line": at[decl], "col": 0}
        lean = {k: g[k] for k in ("decl", "line", "col", "hyps", "target", "text")}
        if g["target"].startswith("Refinement "):
            spec = hehner.show(hehner.Reader(g["target"].removeprefix("Refinement "), defs).all(), defs)
            holes.append({"id": decl, **here, "kind": "to refine", "spec": spec, "text": spec, "lean": [lean]})
            continue
        # A comment after the `sorry` names the case. Two goals of Lean can be parts of one calculation.
        label = re.search(r"sorry -- (\w+)", lines[g["line"] - 1])
        case = label[1] if label and label[1] in calculations.FIRST | calculations.SECOND else None
        gid = f"{decl}.proof" + (f".{case}" if case else "")
        if gid in goals:
            if not label or case:
                sys.exit(f"{path}: duplicate ids")
            goals[gid]["lean"].append(lean)
            continue
        whole = code.split("\n")[here["line"] - 1]
        calc = book.find(calculations.statement(whole, case))
        n = visible.pop(gid, 1)
        # `whole` finds the calculation that joins the cases, when they are all proved.
        goals[gid] = {"id": gid, **here, **({"case": case} if case else {}), "statement": calc.statement,
                      "refinement": whole, "calculation": calc.name, "lines": [n, len(calc.lines)],
                      "text": calc.text(n), "lean": [lean]}
    if visible:
        sys.exit(f"{path}: narration.json gives lines for {', '.join(visible)}, which is not open")
    if code.count(hehner.OPEN) != len(holes):
        sys.exit(f"{path}: the program and the goals disagree about what is not refined")
    ids = [x["id"] for x in [*holes, *goals.values()]]
    if len(set(ids)) != len(ids):
        sys.exit(f"{path}: duplicate ids")
    return program, code, runs, holes, list(goals.values())


def proofs(book, closed, goals, shown, new=()):
    """The whole calculations of the goals that a step closes, then those that join their cases.

    `new` has more refinements to prove, which no step before had as a goal.
    A calculation that another one uses comes before it, unless an earlier step had it (`shown`)."""
    still = {g["refinement"] for g in goals}
    want = [g["statement"] for g in closed] + [g["refinement"] for g in closed if g["refinement"] not in still]
    want += new
    out = []
    for c in map(book.find, want):
        out += [d for d in [*book.uses(c), c] if d not in out and d.name not in shown]
    shown |= {c.name for c in out}
    return [{"calculation": c.name, "statement": c.statement, "text": c.text(), "file": c.path,
             "checked": f"{c.steps} steps, {c.steps} checked by law"} for c in out]


def build():
    """Every file to write, by path. The JSON is the last one."""
    meta = json.loads(read(f"{DOC}/narration.json"))
    files = sorted(glob.glob(f"{STEPS}/Step*.lean"))
    in_lean = [m for m in meta if "b4" not in m]
    if files != [f"{STEPS}/Step{n:02d}.lean" for n in range(1, len(in_lean) + 1)] or in_lean != meta[:len(in_lean)]:
        sys.exit("narration.json and the StepNN.lean files do not match one to one")
    out, steps, prev_goals, prev_holes, program, shown = {}, [], [], [], None, set()
    try:
        book = calculations.Book([(p, read(p), ampheck(p)) for p in CALCS])
        for n, m in enumerate(meta, 1):
            sid = f"s{n:02d}"
            if "b4" in m:
                # The program of the last step in Lean, on the b4 machine.
                name = f"s{len(in_lean):02d}.aptop"
                code, run = b4_step(name, program)
                path, file, holes, goals = None, f"{APTOP}/s{len(in_lean):02d}.b4", [], []
                out[file] = code
                if m["b4"] == "run":
                    run = b4_run(name, program)
                elif m["b4"] != "code":
                    sys.exit(f"narration.json: {m['b4']} is not a thing to do with b4")
            else:
                path, file = f"{STEPS}/Step{n:02d}.lean", f"{APTOP}/{sid}.aptop"
                program, code, runs, holes, goals = lean_step(path, book, dict(m.get("lines", {})), program)
                book.agree(code)
                run = run_step(f"{sid}.aptop", code, runs)
                out[file] = code
            ids, hids = [g["id"] for g in goals], [h["id"] for h in holes]
            closed = [g for g in prev_goals if g["id"] not in ids]
            new = [l for l in code.split("\n") if re.match(r"\w+ ⇐ ", l)] if sid in JOIN else []
            before, hbefore = [g["id"] for g in prev_goals], [h["id"] for h in prev_holes]
            steps.append({
                "id": sid, "title": m["title"], "narration": m["narration"], "dur": m["dur"],
                "slides": m["slides"], "refinement": m["refinement"],
                "file": file, "lean_file": path, "code": code, "run": run,
                "holes": holes, "goals": goals, "proofs": proofs(book, closed, goals, shown, new),
                "remaining": [h["spec"] for h in holes],
                "diff": {
                    "goals_closed": [g["id"] for g in closed],
                    "goals_opened": [i for i in ids if i not in before],
                    "holes_closed": [i for i in hbefore if i not in hids],
                    "holes_opened": [i for i in hids if i not in hbefore],
                }})
            out[f"{APTOP}/{sid}.run"] = run
            prev_goals, prev_holes = goals, holes
            print(f"{sid} slides {m['slides']}: {len(holes)} to refine, {len(goals)} to prove", flush=True)
    except (hehner.Unread, calculations.Unproved) as e:
        sys.exit(f"s{len(steps) + 1:02d}: {e}")
    if prev_goals or prev_holes:
        sys.exit("the last step still has open goals")
    out[JSON] = json.dumps({
        "format": "minavo-lean-steps/1",
        "title": "Fast exponentiation, step by step (Hehner, FMSD lecture 12)",
        "lean_toolchain": read("lean-toolchain").strip(), "steps": steps}, ensure_ascii=False, indent=1) + "\n"
    return out


def write(path, text):
    # Write a new file and rename it, so a stopped run cannot leave half a file.
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = f"{path}.{os.getpid()}.tmp"
    try:
        with open(tmp, "w") as f:
            f.write(text)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


def main(args):
    if args not in ([], ["--check"]):
        sys.exit("usage: fastexp_steps.py [--check]")
    out = build()
    extra = sorted({*glob.glob(f"{APTOP}/s*.aptop"), *glob.glob(f"{APTOP}/s*.run"),
                    *glob.glob(f"{APTOP}/s*.b4")} - set(out))
    if args:
        bad = extra + [p for p, text in out.items() if not os.path.exists(p) or read(p) != text]
        if bad:
            sys.exit("not what Lean, Ampheck and the interpreter print now; run this script without --check:\n"
                     + "\n".join(bad))
        print("all files are what Lean, Ampheck and the interpreter print")
    else:
        # The JSON goes last: until it is there, the old one says what the old state was.
        for path, text in out.items():
            write(path, text)
        for path in extra:
            os.remove(path)
    steps = json.loads(out[JSON])["steps"]
    print(f"{len(steps)} steps, {sum(s['dur'] for s in steps)} seconds")


if __name__ == "__main__":
    main(sys.argv[1:])
