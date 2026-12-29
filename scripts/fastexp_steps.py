#!/usr/bin/env python3
"""Build docs/fastexp-video/hehner-fast-exp.steps.json (minavo-lean-steps/1).

Run from the project root, after `lake build Aptop.Examples.FastExp.Setup`:

    python3 scripts/fastexp_steps.py            # write the JSON
    python3 scripts/fastexp_steps.py --check    # compare it with Lean, write nothing

Titles, slide ranges, narration and the paraphrased `refinement` come from
docs/fastexp-video/narration.json, one entry per StepNN.lean. All goal text
comes from Lean, through scripts/ExtractGoals.lean. The files are elaborated
one at a time. The script stops if a step has a Lean error, if a `sorry` has no
captured goal, or if the last step still has an open goal. Then the old JSON stays.
"""
import glob, json, os, re, subprocess, sys

DOC = "docs/fastexp-video"
STEPS = "Aptop/Examples/FastExp"
# How the open specifications are named on screen, after Hehner's slides.
SPEC = {
    "Z": "z' = x^y",
    "P": "z' = z*x^y",
    "PosP": "y>0 => z' = z*x^y",
    "EvenP": "even y => z' = z*x^y",
    "OddP": "odd y => z' = z*x^y",
    "EvenPosP": "even y and y>0 => z' = z*x^y",
}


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


def build():
    meta = json.loads(read(f"{DOC}/narration.json"))
    files = sorted(glob.glob(f"{STEPS}/Step*.lean"))
    if files != [f"{STEPS}/Step{n:02d}.lean" for n in range(1, len(meta) + 1)]:
        sys.exit("narration.json and the StepNN.lean files do not match one to one")
    steps, prev_goals, prev_holes = [], [], []
    for n, m in enumerate(meta, 1):
        path = f"{STEPS}/Step{n:02d}.lean"
        code = read(path)
        lines = code.split("\n")
        found = extract(path)
        if len(found) != len(re.findall(r"\bsorry\b", code)):
            sys.exit(f"{path}: {len(found)} goals captured, but the text has another number of sorrys")
        holes, goals = [], []
        for g in found:
            decl = g["decl"].split(".")[-1]
            at = {"line": g["line"], "col": g["col"]}
            if g["target"].startswith("Refinement "):
                spec = g["target"].removeprefix("Refinement ")
                holes.append({"id": decl, **at, "kind": "sorry", "spec": SPEC[spec], "text": g["text"]})
                continue
            # A comment after the `sorry` names the case; it keeps the id stable.
            label = re.search(r"sorry -- (\w+)", lines[g["line"] - 1])
            goal = {"id": decl + ".proof" + (f".{label[1]}" if label else "")}
            if label:
                goal["case"] = label[1]
            goals.append({**goal, **at, "hyps": g["hyps"], "target": g["target"], "text": g["text"]})
        ids, hids = [g["id"] for g in goals], [h["id"] for h in holes]
        if len(set(ids + hids)) != len(ids + hids):
            sys.exit(f"{path}: duplicate ids")
        steps.append({
            "id": f"s{n:02d}", "title": m["title"], "narration": m["narration"], "dur": m["dur"],
            "slides": m["slides"], "refinement": m["refinement"], "file": path, "code": code,
            "holes": holes, "goals": goals, "remaining": [h["spec"] for h in holes],
            "diff": {
                "goals_closed": [i for i in prev_goals if i not in ids],
                "goals_opened": [i for i in ids if i not in prev_goals],
                "holes_closed": [i for i in prev_holes if i not in hids],
                "holes_opened": [i for i in hids if i not in prev_holes],
            }})
        prev_goals, prev_holes = ids, hids
        print(f"s{n:02d} slides {m['slides']}: {len(holes)} to refine, {len(goals)} to prove", flush=True)
    if prev_goals or prev_holes:
        sys.exit("the last step still has open goals")
    return {"format": "minavo-lean-steps/1",
           "title": "Fast exponentiation, step by step (Hehner, FMSD lecture 12)",
           "lean_toolchain": read("lean-toolchain").strip(), "steps": steps}


def main(args):
    if args not in ([], ["--check"]):
        sys.exit("usage: fastexp_steps.py [--check]")
    out = build()
    text = json.dumps(out, ensure_ascii=False, indent=1) + "\n"
    path = f"{DOC}/hehner-fast-exp.steps.json"
    if args:
        if read(path) != text:
            sys.exit(f"{path} differs from what Lean prints; run this script without --check")
        print(f"{path} is what Lean prints")
    else:
        # Write a new file and rename it, so a stopped run cannot leave half a file.
        tmp = f"{path}.{os.getpid()}.tmp"
        try:
            with open(tmp, "w") as f:
                f.write(text)
            os.replace(tmp, path)
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
    print(f"{len(out['steps'])} steps, {sum(s['dur'] for s in out['steps'])} seconds")


if __name__ == "__main__":
    main(sys.argv[1:])
