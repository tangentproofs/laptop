#!/usr/bin/env python3
"""Build docs/fastexp-video/hehner-fast-exp.steps.json (minavo-lean-steps/1).

Run from the project root, after `lake build Aptop.Examples.FastExp.Setup`:

    python3 scripts/fastexp_steps.py

Titles, slide ranges, narration and the paraphrased `refinement` come from
docs/fastexp-video/narration.json, one entry per StepNN.lean. All goal text
comes from Lean, through scripts/ExtractGoals.lean. The files are elaborated
one at a time. The script stops if a step has a Lean error, if a `sorry` has no
captured goal, or if the last step still has an open goal.
"""
import json, os, re, subprocess, sys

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


def extract(path):
    env = {**os.environ, "LEAN_NUM_THREADS": "2"}
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/ExtractGoals.lean", path],
                       capture_output=True, text=True, env=env)
    if r.returncode:
        sys.exit(f"{path}: Lean failed\n{r.stdout}\n{r.stderr}")
    return json.loads(r.stdout)["goals"]


def main():
    meta = json.load(open(f"{DOC}/narration.json"))
    steps, prev_goals, prev_holes = [], [], []
    for n, m in enumerate(meta, 1):
        path = f"{STEPS}/Step{n:02d}.lean"
        code = open(path).read()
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
        assert len(set(ids + hids)) == len(ids + hids), f"{path}: duplicate ids"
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
    out = {"format": "minavo-lean-steps/1",
           "title": "Fast exponentiation, step by step (Hehner, FMSD lecture 12)",
           "lean_toolchain": open("lean-toolchain").read().strip(), "steps": steps}
    with open(f"{DOC}/hehner-fast-exp.steps.json", "w") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
        f.write("\n")
    print(f"{len(steps)} steps, {sum(s['dur'] for s in steps)} seconds")


if __name__ == "__main__":
    main()
