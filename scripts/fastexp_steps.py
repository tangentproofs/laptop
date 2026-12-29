#!/usr/bin/env python3
"""Build the aPToP programs, their runs and the steps JSON of the fast exponentiation video.

Run from the project root, after `lake build Aptop.Examples.FastExp.Setup interp`:

    python3 scripts/fastexp_steps.py            # write the files
    python3 scripts/fastexp_steps.py --check    # make them again and compare, write nothing

What comes from where:

* Titles, slide ranges, narration and the short `refinement`: docs/fastexp-video/narration.json.
* The program of a step, aptop/sNN.aptop: the refinements that Aptop/Examples/FastExp/StepNN.lean
  states, translated by scripts/hehner.py. So Lean checks the refinements that the interpreter runs.
* The obligations: the goals that Lean prints (scripts/ExtractGoals.lean), translated by
  scripts/hehner.py. The Lean text is kept next to each one, in `lean`.
* The transcript of a step, aptop/sNN.run: what the interpreter printed.

The script stops, and the old files stay, if Lean finds an error, if a `sorry` has no captured
goal, if some Lean text cannot be translated, if a run fails or gives a wrong answer, or if the
last step still has something open.
"""
import glob, json, os, re, subprocess, sys, tempfile
from fractions import Fraction

import hehner

DOC = "docs/fastexp-video"
APTOP = f"{DOC}/aptop"
JSON = f"{DOC}/hehner-fast-exp.steps.json"
STEPS = "Aptop/Examples/FastExp"
DEFS = ["Aptop/ProgramTheory/FastExp.lean", f"{STEPS}/Setup.lean"]
INTERP = os.path.abspath(os.environ.get("INTERP_BIN", ".lake/build/bin/interp"))

# The same four runs at each step, so that a viewer can compare the steps.
RUNS = [["--x=2", "--y=10"], ["--x=3", "--y=5"], ["--x=1.5", "--y=4"], ["--x=7", "--y=0"]]
# A step whose Lean file states no refinement measures the program of the step before it.
# There is no `log` in the interpreter: `t` is the floor of `log n` when 2^t ≤ n < 2^(t+1).
TABLE = """-- Run it for each y from 0 to m-1. Keep the first 19 times, and test them all.
times:= []. agrees:= ⊤.
for n:= 0;..m do
  x:= 1. y:= n. t:= 0. Z.
  if n<19 then times:= times+[t] fi.
  agrees:= agrees ∧ (n=0 ∨ 2^t≤n ∧ n<2^(t+1))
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
        sys.exit(f"{path}: Lean failed\n{r.stdout}\n{r.stderr}")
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


def build():
    """Every file to write, by path. The JSON is the last one."""
    meta = json.loads(read(f"{DOC}/narration.json"))
    files = sorted(glob.glob(f"{STEPS}/Step*.lean"))
    if files != [f"{STEPS}/Step{n:02d}.lean" for n in range(1, len(meta) + 1)]:
        sys.exit("narration.json and the StepNN.lean files do not match one to one")
    out, steps, prev_goals, prev_holes, program = {}, [], [], [], None
    for n, m in enumerate(meta, 1):
        path, name = f"{STEPS}/Step{n:02d}.lean", f"s{n:02d}.aptop"
        source = read(path)
        lines = source.split("\n")
        found = extract(path)
        if len(found) != len(re.findall(r"\bsorry\b", source)):
            sys.exit(f"{path}: {len(found)} goals captured, but the text has another number of sorrys")
        holes, goals = [], []
        try:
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
                    spec = hehner.fact(g["target"].removeprefix("Refinement "), defs)
                    holes.append({"id": decl, **here, "kind": "to refine", "spec": spec, "text": spec,
                                  "lean": lean})
                    continue
                facts, target, text = hehner.obligation(g["hyps"], g["target"], defs)
                # A comment after the `sorry` names the case; it keeps the id stable.
                label = re.search(r"sorry -- (\w+)", lines[g["line"] - 1])
                goal = {"id": decl + ".proof" + (f".{label[1]}" if label else ""), **here}
                if label:
                    goal["case"] = label[1]
                goals.append({**goal, "hyps": facts, "target": target, "text": text, "lean": lean})
        except hehner.Unread as e:
            sys.exit(f"{path}: {e}")
        if code.count(hehner.OPEN) != len(holes):
            sys.exit(f"{path}: the program and the goals disagree about what is not refined")
        ids, hids = [g["id"] for g in goals], [h["id"] for h in holes]
        if len(set(ids + hids)) != len(ids + hids):
            sys.exit(f"{path}: duplicate ids")
        run = run_step(name, code, runs)
        steps.append({
            "id": f"s{n:02d}", "title": m["title"], "narration": m["narration"], "dur": m["dur"],
            "slides": m["slides"], "refinement": m["refinement"],
            "file": f"{APTOP}/{name}", "lean_file": path, "code": code, "run": run,
            "holes": holes, "goals": goals, "remaining": [h["spec"] for h in holes],
            "diff": {
                "goals_closed": [i for i in prev_goals if i not in ids],
                "goals_opened": [i for i in ids if i not in prev_goals],
                "holes_closed": [i for i in prev_holes if i not in hids],
                "holes_opened": [i for i in hids if i not in prev_holes],
            }})
        out[f"{APTOP}/{name}"] = code
        out[f"{APTOP}/s{n:02d}.run"] = run
        prev_goals, prev_holes = ids, hids
        print(f"s{n:02d} slides {m['slides']}: {len(holes)} to refine, {len(goals)} to prove", flush=True)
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
    extra = sorted({*glob.glob(f"{APTOP}/s*.aptop"), *glob.glob(f"{APTOP}/s*.run")} - set(out))
    if args:
        bad = extra + [p for p, text in out.items() if not os.path.exists(p) or read(p) != text]
        if bad:
            sys.exit("not what Lean and the interpreter print now; run this script without --check:\n"
                     + "\n".join(bad))
        print("all files are what Lean and the interpreter print")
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
