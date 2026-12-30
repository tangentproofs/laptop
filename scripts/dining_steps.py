#!/usr/bin/env python3
"""Build the runs, the calculations, the steps JSON and the storyboard of the dining philosophers video.

Run from the project root, after `lake build interp ampheck Aptop.Examples.Dining.Calc`:

    python3 scripts/dining_steps.py            # write the files
    python3 scripts/dining_steps.py --check    # make them again and compare, write nothing

What comes from where, all under docs/dining-video:

* narration.json, by hand: titles, slides, narration, and what each run must show.
* aptop/sNN.aptop, by hand: the program of each step, for our aPToP interpreter.
* aptop/sNN.run: what the interpreter printed.
* ampheck/sNN.calc: one calculation for each obligation that closes at the step, checked by Ampheck.
  `calculation` below writes them. Aptop/Examples/Dining/Calc.lean proves them again in Lean.
* ampheck/sweep.txt: the same calculations for every pair of philosophers that a rule allows.
  They are checked here, and only the counts are kept.
* hehner-dining.steps.json (minavo-lean-steps/1) and storyboard.md: all of this together.

The script stops, and the old files stay, if a run or a calculation does not show what it must.
"""
import glob, json, os, re, subprocess, sys, tempfile

DOC = "docs/dining-video"
JSON = f"{DOC}/hehner-dining.steps.json"
INTERP = os.path.abspath(os.environ.get("INTERP_BIN", ".lake/build/bin/interp"))
AMPHECK = os.path.abspath(os.environ.get("AMPHECK_BIN", ".lake/build/bin/ampheck"))
N = 5


def read(path):
    with open(path) as f:
        return f.read()


# ---- The calculations -------------------------------------------------------------------------

# An action on philosopher or chopstick i: the variable that it assigns, and the value.
# Each chopstick is a variable of its own, because Ampheck has no arrays.
ACTIONS = {
    "think": lambda i: (f"thoughts{i}", f"thoughts{i} + 1"),
    "eat": lambda i: (f"meals{i}", f"meals{i} + if chopstick{i} ∧ chopstick{(i + 1) % N} then 1 else 0 fi"),
    "up": lambda i: (f"chopstick{i}", "⊤"),
    "down": lambda i: (f"chopstick{i}", "⊥"),
}
VAR = re.compile(r"(?:chopstick|thoughts|meals)\d")
ALL = [f"{v}{i}" for v in ("chopstick", "thoughts", "meals") for i in range(N)]

# Each rule: its two actions, when Hehner allows it, and the pair i, j that the video shows.
RULES = {
    "think-think": ("think", "think", lambda i, j: i != j, (0, 2)),
    "think-up": ("think", "up", lambda i, j: True, (0, 1)),
    "think-down": ("think", "down", lambda i, j: True, (0, 2)),
    "think-eat": ("think", "eat", lambda i, j: True, (0, 2)),
    "up-up": ("up", "up", lambda i, j: i != j, (0, 1)),
    "up-down": ("up", "down", lambda i, j: i != j, (0, 2)),
    "down-down": ("down", "down", lambda i, j: i != j, (0, 1)),
    "eat-up": ("eat", "up", lambda i, j: i != j and (i + 1) % N != j, (0, 3)),
    "eat-down": ("eat", "down", lambda i, j: i != j and (i + 1) % N != j, (0, 4)),
    "eat-eat": ("eat", "eat", lambda i, j: i != j and (i + 1) % N != j and i != (j + 1) % N, (0, 2)),
}


def used(*actions):
    """The variables that the actions assign or use, in the order of `ALL`."""
    found = {v for a, i in actions for part in ACTIONS[a](i) for v in VAR.findall(part)}
    return [v for v in ALL if v in found]


def header(variables):
    groups = (("bin", [v for v in variables if v.startswith("chopstick")]),
              ("int", [v for v in variables if not v.startswith("chopstick")]))
    return "".join(f"state {', '.join(vs)}: {d}\n" for d, vs in groups if vs) + "laws boolean\n"


def final_values(actions):
    """The final value of each assigned variable, in terms of the initial ones."""
    values = {}
    for v, e in (ACTIONS[a](i) for a, i in reversed(actions)):
        # A later assignment to the same variable wins, so it is put in last.
        values = {v: e, **{w: VAR.sub(lambda m: e if m[0] == v else m[0], x) for w, x in values.items()}}
    return values


def final(variables, values):
    return " ∧ ".join(f"{v}′ = {values.get(v, v)}" for v in variables)


def sequence(actions, variables, before="", after=""):
    """The lines of `A. B. C = the final value of each variable`, the last action first."""
    todo = [ACTIONS[a](i) for a, i in actions]
    text = [f"{v}:= {e}" for v, e in todo]
    todo.pop()
    lines = [(f"{before}{'. '.join(text)}{after}", "assignment")]
    while todo:
        rest = final(variables, final_values(actions[len(todo):]))
        lines.append((f"{before}{'. '.join(text[:len(todo)])}. ({rest}){after}", "substitution law"))
        todo.pop()
    return lines + [(f"{before}{final(variables, final_values(actions))}{after}", "")]


def layout(name, lines):
    first, last = lines[0][0], lines[-1][0]
    out = [f"theorem {name}: ({first}) ≡ ({last})"]
    for n, (text, law) in enumerate(lines):
        out.append(f"{'=' if n else ' '}   {text}" + (f"          {law}" if law else ""))
    return "\n".join(out) + "\n"


def calculation(actions, variables):
    name = " then ".join(f"{a} {'zero one two three four'.split()[i]}" for a, i in actions)
    return layout(name, sequence(actions, variables))


def rule_file(rule, i, j):
    """The two calculations of a rule for one pair, as a file. The state has the variables that the
    two actions use: the time that Ampheck needs grows very fast with the number of variables."""
    a, b, _, _ = RULES[rule]
    vs = used((a, i), (b, j))
    # Both orders, because `||` has no order. Their last lines must be the same.
    texts = [calculation([(a, i), (b, j)], vs), calculation([(b, j), (a, i)], vs)]
    if len({t.splitlines()[-1] for t in texts}) != 1:
        sys.exit(f"{rule} for {i} and {j}: the order changes the result")
    return header(vs) + "\n" + "\n".join(texts)


def deadlock_calculation():
    """From every state, `P 0` has a final state: ∃σ′· P 0."""
    acts = [("think", 0), ("up", 0), ("up", 1), ("eat", 0), ("down", 0), ("down", 1)]
    vs = used(*acts)
    dom = {v: "bin" if v.startswith("chopstick") else "int" for v in vs}
    ex = lambda names: "".join(f"∃{v}′: {dom[v]}· " for v in names)
    lines = sequence(acts, vs, ex(vs) + "(", ")")
    values = final_values(acts)
    left, kept = list(vs), []
    while left:
        # An int needs no membership; a bin leaves `⊥: bin`, which the rule `domain` makes ⊤ below.
        lines[-1] = (lines[-1][0], "one point")
        v = left.pop()
        if dom[v] == "bin":
            kept.insert(0, f"{values[v]}: bin")
        body = " ∧ ".join(kept + [f"{w}′ = {values[w]}" for w in left]) or "⊤"
        lines.append((f"{ex(left)}({body})" if left else body, ""))
    for n in range(len(kept)):
        lines[-1] = (lines[-1][0], "domain")
        lines.append((" ∧ ".join(["⊤"] * (n + 1) + kept[n + 1:]), ""))
    for n in range(len(kept) - 1, 0, -1):
        lines[-1] = (lines[-1][0], "identity")
        lines.append((" ∧ ".join(["⊤"] * n), ""))
    return layout("philosopher zero has a final state", lines)


def deadlock_file():
    return header(used(("think", 0), ("eat", 0))) + "\n" + deadlock_calculation()


def ampheck(path):
    """The verdict of Ampheck for each theorem of a file, by name; or None if it refuses the file."""
    try:
        r = subprocess.run([AMPHECK, f"--check={path}"], capture_output=True, text=True, timeout=300)
    except (OSError, subprocess.TimeoutExpired) as e:
        sys.exit(f"{path}: Ampheck did not run: {e}")
    if r.returncode:
        return None
    out = {}
    for line in r.stdout.splitlines():
        m = re.fullmatch(r"(.+?): .* — ((\d+) steps?, (\d+) checked by law)", line)
        if not m or m[3] != m[4]:
            sys.exit(f"{path}: Ampheck left something open: {line}")
        out[m[1]] = m[2]
    return out


def check_text(text):
    with tempfile.TemporaryDirectory() as tmp:
        with open(f"{tmp}/sweep.calc", "w") as f:
            f.write(text)
        return ampheck(f"{tmp}/sweep.calc")


def sweep():
    """Check each rule for every pair that it allows."""
    out = ["# What Ampheck checked for each rule: every pair i, j that the rule allows, in both orders.",
           "# The state has the variables that the two actions use, and no others."]
    for rule, (a, b, allowed, _) in RULES.items():
        pairs = [(i, j) for i in range(N) for j in range(N) if allowed(i, j) and (a != b or i < j)]
        for i, j in pairs:
            text = rule_file(rule, i, j)
            if len(check_text(text) or ()) != 2:
                sys.exit(f"{rule} for {i} and {j}: Ampheck refused it")
        # Ampheck must refuse the last pair when the last line is wrong.
        good = text.rstrip().rsplit(" = ", 1)
        if check_text(f"{good[0]} = {'⊥' if good[1] == '⊤' else '⊤' if good[1] == '⊥' else '7'}\n") is not None:
            sys.exit(f"{rule}: Ampheck accepted a wrong calculation")
        out.append(f"{rule}: {len(pairs)} pairs, {2 * len(pairs)} calculations")
    return "\n".join(out) + "\n"


# ---- The runs ---------------------------------------------------------------------------------

def interp(args, name):
    """What the interpreter prints for one run, and whether it refused the program."""
    try:
        r = subprocess.run([INTERP, *args, name], cwd=f"{DOC}/aptop", capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired) as e:
        sys.exit(f"{name}: the interpreter did not run: {e}")
    if r.returncode == 0 and not r.stderr:
        return r.stdout, False
    if r.stderr.startswith("interp: both processes of a || assign chopstick ") and not r.stdout:
        return r.stderr, True
    sys.exit(f"{name} {' '.join(args)}: the interpreter failed ({r.returncode})\n{r.stdout}{r.stderr}")


def state(line):
    """The philosophers' part of a final state."""
    return tuple(re.findall(r"(?:chopstick|thoughts|meals) = \[[^]]*\]", line))


def run_step(m, name, states):
    """The transcript of a step, after a check that it shows what narration.json says."""
    out, seen, refused, times = "", [], [], []
    for n, args in enumerate(m["runs"], 1):
        text, no = interp(args.split(), name)
        out += f"$ interp {args} {name}\n{text}"
        if no:
            refused.append(n)
            times.append(None)
            continue
        got = {t for t in re.findall(r"time = (\S+)", text)}
        times.append(int(got.pop()) if len(got) == 1 else None)
        seen.append({state(line) for line in text.splitlines()})
    if refused != m.get("refused", []):
        sys.exit(f"{name}: runs {refused} were refused, not {m.get('refused', [])}")
    if "times" in m and m["times"] != [times[n] for n in range(len(m["times"]))]:
        sys.exit(f"{name}: the times are {times}, not {m['times']}")
    # `same`: the runs agree on the final state, all of them, or in groups of this size.
    if same := m.get("same"):
        size = len(seen) if same is True else same
        for k in range(0, len(seen) - size + 1, size):
            if any(s != seen[k] for s in seen[k:k + size]):
                sys.exit(f"{name}: runs {k + 1} to {k + size} do not agree")
    if "as_before" in m and seen[0] != states[m["as_before"] - 1][0]:
        sys.exit(f"{name}: not the final state of step {m['as_before']}")
    states.append(seen)
    return out


# ---- All together -----------------------------------------------------------------------------

def build():
    """Every file to write, by path. The JSON is the last one."""
    data = json.loads(read(f"{DOC}/narration.json"))
    meta, rules = data["steps"], data["rules"]
    files = sorted(glob.glob(f"{DOC}/aptop/s*.aptop"))
    if files != [f"{DOC}/aptop/s{n:02d}.aptop" for n in range(1, len(meta) + 1)]:
        sys.exit("narration.json and the aptop/sNN.aptop files do not match one to one")
    if set(rules) != {*RULES, "deadlock"}:
        sys.exit("narration.json and RULES name different obligations")
    out, steps, open_, states = {}, [], [], []
    counts = sweep()
    out[f"{DOC}/ampheck/sweep.txt"] = counts
    for n, m in enumerate(meta, 1):
        sid = f"s{n:02d}"
        opens, closes = m.get("opens", []), m.get("closes", [])
        if [g for g in closes if g not in open_ + opens]:
            sys.exit(f"{sid}: closes something that is not open")
        now = [g for g in open_ + opens if g not in closes]
        run = run_step(m, f"{sid}.aptop", states)
        out[f"{DOC}/aptop/{sid}.run"] = run
        calcs = []
        for k in closes + m.get("calcs", []):
            # One file for each obligation, because each has its own state.
            path = f"{DOC}/ampheck/{sid}-{k}.calc"
            if k == "deadlock":
                text = deadlock_file()
            elif k == "wrong":
                vs = used(("up", 1))
                text = header(vs) + "\n" + "\n".join(
                    calculation(acts, vs) for acts in ([("up", 1), ("down", 1)], [("down", 1), ("up", 1)]))
            else:
                text = rule_file(k, *RULES[k][3])
            verdict = check_text(text)
            if verdict is None or len(verdict) != text.count("theorem "):
                sys.exit(f"{path}: Ampheck refused it")
            out[path] = text
            entry = {"id": k, "file": path, "text": text, "verdict": verdict}
            if k in closes:
                entry["closes"] = rules[k]
            if k in RULES:
                entry["all_pairs"] = re.search(rf"^{k}: (.*)$", counts, re.M)[1]
            calcs.append(entry)
        steps.append({
            "id": sid, "title": m["title"], "narration": m["narration"], "dur": m["dur"],
            "slides": m["slides"], "refinement": m["refinement"],
            "file": f"{DOC}/aptop/{sid}.aptop", "code": read(f"{DOC}/aptop/{sid}.aptop"), "run": run,
            "holes": [], "goals": [{"id": g, **rules[g]} for g in now],
            "calculations": calcs, "remaining": [],
            "diff": {"goals_closed": closes, "goals_opened": opens, "holes_closed": [], "holes_opened": []}})
        open_ = now
        print(f"{sid} slides {m['slides']}: {len(m['runs'])} runs, {len(calcs)} calculation files, {len(now)} to prove",
              flush=True)
    if open_:
        sys.exit("the last step still has open obligations")
    result = {"format": "minavo-lean-steps/1",
              "title": "Dining philosophers, step by step (Hehner, FMSD lecture 29)",
              "lean_toolchain": read("lean-toolchain").strip(), "steps": steps}
    out[f"{DOC}/storyboard.md"] = storyboard(result, read(f"{DOC}/storyboard-notes.md"), counts)
    out[JSON] = json.dumps(result, ensure_ascii=False, indent=1) + "\n"
    return out


def storyboard(data, notes, counts):
    """storyboard-notes.md, with the steps and the counts put in at the two marks."""
    steps, total = data["steps"], sum(s["dur"] for s in data["steps"])
    part = [f"Length: {total} seconds ({total / 60:.1f} minutes), {len(steps)} steps.\n"]
    for s in steps:
        a, b = s["slides"]
        part.append(f"### {s['id']}: {s['title']} (slide{f' {a}' if a == b else f's {a}-{b}'}, {s['dur']} s)\n")
        part.append(f"{s['narration']}\n")
        part.append(f"Program ({s['file'].split('/')[-1]}, after the definitions):\n\n```\n"
                    + s["code"].split("\n\n", 1)[1].rstrip() + "\n```\n")
        part.append(f"Run:\n\n```\n{s['run'].rstrip()}\n```\n")
        for c in s["calculations"]:
            what = f"`{c['closes']['text']}`" + (f" if {c['closes']['when']}" if c["closes"]["when"] else "") \
                if "closes" in c else "the order decides the result"
            part.append(f"Ampheck, {what}:\n\n```\n{c['text'].rstrip()}\n```\n")
        left = ", ".join(g["id"] for g in s["goals"])
        part.append(f"To prove: {left or 'nothing open'}.\n")
    for mark, text in (("<!-- steps -->", "\n".join(part).rstrip()),
                       ("<!-- counts -->", "```\n" + counts.rstrip() + "\n```")):
        if notes.count(mark) != 1:
            sys.exit(f"storyboard-notes.md needs {mark} one time")
        notes = notes.replace(mark, text)
    return "<!-- Made by scripts/dining_steps.py from storyboard-notes.md. Do not edit. -->\n" + notes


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
        sys.exit("usage: dining_steps.py [--check]")
    out = build()
    extra = sorted({*glob.glob(f"{DOC}/ampheck/*.calc"), *glob.glob(f"{DOC}/aptop/*.run")} - set(out))
    if args:
        bad = extra + [p for p, text in out.items() if not os.path.exists(p) or read(p) != text]
        if bad:
            sys.exit("not what the interpreter and Ampheck give now; run this script without --check:\n"
                     + "\n".join(bad))
        print("all files are what the interpreter and Ampheck give")
        return
    # The JSON goes last: until it is there, the old one says what the old state was.
    for path, text in out.items():
        write(path, text)
    for path in extra:
        os.remove(path)


if __name__ == "__main__":
    main(sys.argv[1:])
