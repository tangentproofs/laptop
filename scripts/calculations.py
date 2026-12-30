"""The calculations of the video: read from the `.calc` files, and checked by Ampheck.

A calculation is found by what it proves. So the one that a step shows is always about the
refinement that the program of that step has, and not only a calculation with the same name.
"""
import re


class Unproved(Exception):
    """There is no calculation that Ampheck checked for this."""


def same(text):
    """Text without the differences of layout between the program and a `.calc` file."""
    return re.sub(r"\s", "", text).replace("⟸", "⇐").replace("–", "-")


class Calculation:
    def __init__(self, path, name, statement, lines):
        self.path, self.name, self.statement, self.lines = path, name, statement, lines
        self.steps = len(lines) - 1

    def hints(self):
        """The laws and the calculations that the steps name."""
        # The first four columns of a line are the margin, with the connective.
        said = [re.split(r"\s{2,}", l[4:])[1:] for l in self.lines[:-1]]
        return [h.strip() for l in said for part in l for h in part.split(",")]

    def text(self, n=None):
        """The first `n` lines, or all. The last line shown has no hint: its step is not shown."""
        if n is None:
            return "\n".join(self.lines)
        if not 1 <= n < len(self.lines):
            raise Unproved(f"{self.name} has no unfinished form of {n} lines")
        last = self.lines[n - 1]
        return "\n".join(self.lines[:n - 1] + [last[:4] + re.split(r"\s{2,}", last[4:])[0]])


def parse(path, text):
    """The specifications and the calculations of a file."""
    specs, calcs, count = {}, [], {}
    for block in re.split(r"\n\s*\n", re.sub(r"(?m)^#.*\n?", "", text)):
        head, *lines = block.strip("\n").split("\n")
        if m := re.match(r"(theorem (.*?): |refine )(.*)", head):
            name = m[2]
            if name is None:
                lhs = re.split("[⟸⇐]", m[3])[0].strip()
                count[lhs] = count.get(lhs, 0) + 1
                name = f"{lhs} refinement {count[lhs]}"
            calcs.append(Calculation(path, name, m[3], [l.rstrip() for l in lines]))
        for l in [head, *lines]:
            if m := re.match(r"spec (\w+) = (.*)", l):
                specs[m[1]] = m[2]
    return specs, calcs


def confirm(calcs, said):
    """Ampheck's answer must name each calculation, with every step checked by a law."""
    want = [f"{c.name}: … — {c.steps} steps, {c.steps} checked by law" for c in calcs]
    got = [re.sub(r"^(.*?): .* — ", r"\1: … — ", l) for l in said.strip().splitlines()]
    if want != got:
        bad = [g for g in got if g not in want] or [w for w in want if w not in got]
        raise Unproved("Ampheck did not check each step by a law:\n" + "\n".join(bad))


class Book:
    """All calculations of the video."""

    def __init__(self, files):
        """`files` is a list of (path, text, Ampheck's answer)."""
        self.specs, self.calcs = {}, {}
        for path, text, said in files:
            specs, calcs = parse(path, text)
            confirm(calcs, said)
            self.specs.update(specs)
            for c in calcs:
                if same(c.statement) in self.calcs:
                    raise Unproved(f"two calculations prove {c.statement}")
                self.calcs[same(c.statement)] = c

    def find(self, statement):
        if same(statement) not in self.calcs:
            raise Unproved(f"no calculation proves {statement}")
        return self.calcs[same(statement)]

    def uses(self, calc):
        """The other calculations that `calc` names, each after those that it needs itself."""
        named = {c.name: c for c in self.calcs.values()}
        out = []
        for h in calc.hints():
            if h in named and named[h] not in out:
                out += [c for c in [*self.uses(named[h]), named[h]] if c not in out]
        return out

    def agree(self, code):
        """The names in the program `code` stand for what they stand for in the calculations."""
        for name, meaning in re.findall(r"^-- (\w+) is  (.*)$", code, re.M):
            if name not in self.specs or same(self.specs[name]) != same(meaning):
                raise Unproved(f"{name} is {meaning} in the program, but not in the calculations")


# Which half of an `if` a case is. A label that is not here is a part of one calculation.
FIRST, SECOND = {"zero", "even"}, {"positive", "odd"}


def statement(line, label):
    """What must be proved for the refinement `line` of a program, or for one case of it."""
    m = re.fullmatch(r"(\w+) ⇐ if (.*) then (.*) else (.*) fi", line)
    if label in FIRST | SECOND:
        if not m:
            raise Unproved(f"a case of {line}, which has no cases")
        return f"{m[1]} ⇐ {m[2]} ∧ {m[3]}" if label in FIRST else f"{m[1]} ⇐ ¬{m[2]} ∧ {m[4]}"
    return line
