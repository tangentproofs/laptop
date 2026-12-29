"""Lean text of the fast exponentiation steps, written in Hehner's notation.

This reads the small part of Lean that `Aptop/Examples/FastExp` and the goals
printed for it use, and writes it in two ways:

* `show`: a specification or an obligation, as on Hehner's slides;
* `code`: a program that the aPToP interpreter runs.

Anything else is a `Unread` error. Nothing is guessed and nothing is left out,
so an obligation on the screen is always a full reading of what Lean printed.
"""
import re


class Unread(Exception):
    """Text that this file does not know how to read."""


TOKEN = re.compile(r"\s*(s'?\.[xyzt](?![\w'])|[A-Za-z_][\w.'₀-₉]*|\d+|;;|:=|=>|[⇐∧¬=<≤+\-*/^↑(){},:]|ℕ∞)")
STATE = ("x", "y", "z", "t")
# How tightly each form binds, loosest first.
LEVEL = {"⇐": 0, ".": 1, ":=": 2, "⇒": 3, "∧": 4, "=": 5, "<": 5, "≤": 5, ">": 5, "≥": 5,
         "+": 6, "-": 6, "*": 7, "/": 7, "^": 8}


def tokens(text):
    out, at = [], 0
    text = text.rstrip()
    while at < len(text):
        m = TOKEN.match(text, at)
        if not m:
            raise Unread(f"cannot read {text[at:at + 30]!r} in {text!r}")
        out.append(m[1])
        at = m.end()
    return out


class Reader:
    """A recursive descent parser. Trees are tuples: ("bin", op, a, b), ("var", v), ..."""

    def __init__(self, text, defs):
        self.text, self.toks, self.at, self.defs = text, tokens(text), 0, defs

    def peek(self):
        return self.toks[self.at] if self.at < len(self.toks) else None

    def take(self, want=None):
        t = self.peek()
        if t is None or (want is not None and t != want):
            raise Unread(f"expected {want or 'more'!r}, found {t!r} in {self.text!r}")
        self.at += 1
        return t

    def all(self):
        e = self.refines()
        if self.peek() is not None:
            raise Unread(f"{self.peek()!r} is left over in {self.text!r}")
        return e

    def refines(self):
        a = self.seq()
        if self.peek() == "⇐":
            self.take()
            return ("bin", "⇐", a, self.seq())
        return a

    def seq(self):
        a = self.conj()
        if self.peek() == ";;":
            self.take()
            return ("bin", ".", a, self.seq())
        return a

    def conj(self):
        a = self.neg()
        if self.peek() == "∧":
            self.take()
            return ("bin", "∧", a, self.conj())
        return a

    def neg(self):
        if self.peek() == "¬":
            self.take()
            return ("not", self.neg())
        a = self.left(("+", "-"))
        if self.peek() in ("=", "<", "≤"):
            op = self.take()
            return ("bin", op, a, self.left(("+", "-")))
        return a

    def left(self, ops):
        def below():
            return self.left(("*", "/")) if ops == ("+", "-") else self.power()
        a = below()
        while self.peek() in ops:
            op = self.take()
            a = ("bin", op, a, below())
        return a

    def power(self):
        a = self.app()
        if self.peek() == "^":
            self.take()
            return ("bin", "^", a, self.power())
        return a

    def fun(self):
        """`fun s => e` or `(fun s => e)`: its body."""
        if self.peek() == "(":
            self.take()
            e = self.fun()
            self.take(")")
            return e
        self.take("fun")
        while self.peek() != "=>":
            if self.take() not in ("s", "s'", "x", "_"):
                raise Unread(f"unknown bound variable in {self.text!r}")
        self.take()
        return self.refines()

    def app(self):
        t = self.take()
        if t == "↑":
            return self.app()
        if t == "(":
            e = self.refines()
            if self.peek() == ":":
                self.take()
                self.take("ℕ∞")
            self.take(")")
            return e
        if t.isdigit():
            return ("num", t)
        if m := re.fullmatch(r"s('?)\.([xyzt])", t):
            return ("var", m[2] + ("′" if m[1] else ""))
        if t == "fun":
            self.at -= 1
            return self.fun()
        if t == "if":
            c = self.refines()
            self.take("then")
            a = self.refines()
            self.take("else")
            return ("if", c, a, self.refines())
        if t in ("assignX", "assignY", "assignZ"):
            return ("bin", ":=", ("var", t[-1].lower()), self.fun())
        if t == "tick":
            return ("bin", ":=", ("var", "t"), ("bin", "+", ("var", "t"), ("num", "1")))
        if t in ("cond", "Spec.cond"):
            return ("if", self.fun(), self.app(), self.app())
        if t == "guard":
            return ("bin", "⇒", self.fun(), self.app())
        if t == "Spec.and":
            return ("bin", "∧", self.app(), self.app())
        if t in ("Even", "Odd"):
            return ("call", t.lower(), self.app())
        if t == "Nat.log":
            self.take("2")
            return ("call", "floor", ("call", "log", self.app()))
        if t == "ok" or t in self.defs:
            return self.applied(t)
        raise Unread(f"unknown name {t!r} in {self.text!r}")

    def applied(self, name):
        """A specification, alone or between two states: `P`, `P s s'`, `P { x := e, ... } s'`."""
        if self.peek() == "s":
            self.take()
            now = {}
        elif self.peek() == "{":
            self.take()
            now = {}
            while True:
                field = self.take()
                self.take(":=")
                now[field] = self.refines()
                if self.take() == "}":
                    break
            if sorted(now) != sorted(STATE):
                raise Unread(f"a state without all its variables in {self.text!r}")
        else:
            return ("name", name)
        self.take("s'")
        return ("name", "ok") if name == "ok" and not now else subst(unfold(("name", name), self.defs, ()), now)


def unfold(e, defs, keep=("T",)):
    """Replace the names of specifications by what they stand for, except those in `keep`."""
    if e[0] == "name":
        if e[1] == "ok" or e[1] in keep:
            return e
        return unfold(defs[e[1]], defs, keep)
    return tuple(unfold(a, defs, keep) if isinstance(a, tuple) else a for a in e)


def subst(e, now):
    """The Substitution Law: the values `now` in place of the variables."""
    if e == ("name", "ok"):
        raise Unread("ok with changed variables")
    if e[0] == "var":
        return now.get(e[1], e)
    return tuple(subst(a, now) if isinstance(a, tuple) else a for a in e)


def definitions(*sources):
    """The specifications that Lean source text defines, each with its tree."""
    defs = {}
    for text in sources:
        for m in re.finditer(r"^(?:def|abbrev) (?!tick )(\w+) : Spec ES := (.*(?:\n +\S.*)*)", text, re.M):
            defs[m[1]] = ("num", "0")  # known while its own text is read
            defs[m[1]] = Reader(m[2], defs).all()
    return defs


def refinements(source, defs):
    """The refinements a step file states: (declaration, left side, body or None)."""
    out = []
    source = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    for d in re.split(r"^(?=def |theorem |abbrev |end |mutual)", source, flags=re.M):
        if m := re.match(r"def (\S+) : Refinement (\w+) := by sorry\s*$", d):
            out.append((m[1], Reader(m[2], defs).all(), None))
        elif m := re.match(r"def (\S+) : Refinement (\w+) where\s+body := (.*?)\s+proof := ", d, re.S):
            out.append((m[1], Reader(m[2], defs).all(), Reader(m[3], defs).all()))
        elif m := re.match(r"theorem (\S+)\s*:\s*(.*?) :=\s", d, re.S):
            # A conjunction of refinements is one theorem with many lines.
            todo = [Reader(m[2], defs).all()]
            while todo:
                e = todo.pop(0)
                if e[:2] == ("bin", "∧"):
                    todo = [e[2], e[3]] + todo
                elif e[:2] == ("bin", "⇐"):
                    out.append((m[1], e[2], e[3]))
                else:
                    raise Unread(f"theorem {m[1]} is not a refinement")
        elif re.match(r"theorem |def .*Refinement", d):
            raise Unread(f"cannot read {d!r}")
    return out


def write(e, level=0, code=False):
    """The text of a tree, in parentheses if it binds more loosely than `level`."""
    kind = e[0]
    if kind in ("num", "var"):
        return e[1]
    if kind == "name":
        return e[1]
    if kind == "not":
        if e[1][:2] == ("bin", "="):
            gap = "" if "num" in (e[1][2][0], e[1][3][0]) else " "
            text = write(e[1][2], 6, code) + f"{gap}⧧{gap}" + write(e[1][3], 6, code)
            return f"({text})" if level > 5 else text
        # Tightest, as in the book, so a comparison under it needs parentheses.
        return "¬" + write(e[1], 9, code)
    if kind == "call":
        text = f"{e[1]} {write(e[2], 10, code)}"
        return f"({text})" if level > 9 else text
    if kind == "if":
        return "if {} then {} else {} fi".format(*(write(a, 0, code) for a in e[1:]))
    _, op, a, b = e
    if op in ("<", "≤") and a[0] == "num":
        op, a, b = {"<": ">", "≤": "≥"}[op], b, a  # `0 < y` is `y>0` on the slides
    n = LEVEL[op]
    right = op in (".", "∧", "⇒")
    left_text = write(a, n + 1 if right or n == 5 or op == "^" else n, code)
    right_text = write(b, n if right or op == "^" else n + 1, code)
    if op == ".":
        text = f"{left_text}. {right_text}"
    elif op == ":=":
        text = f"{left_text}:= {right_text}"
    elif n == 5:
        gap = "" if "num" in (a[0], b[0]) else " "
        text = f"{left_text}{gap}{op}{gap}{right_text}"
    elif op == "/" and code:
        text = f"{left_text} div {right_text}"
    elif n >= 6:
        text = left_text + {"*": "×"}.get(op, op) + right_text
    else:
        text = f"{left_text} {op} {right_text}"
    return f"({text})" if level > n else text


def show(e, defs):
    """A specification or an obligation as on the slides, `T` by its name."""
    return write(unfold(e, defs))


def fact(text, defs):
    """One line of a goal: a hypothesis without its name, or the target."""
    e = Reader(text, defs).all()
    if e[:2] == ("bin", "⇐"):
        return f"{show(e[2], defs)}\n⇐ {show(e[3], defs)}"
    return show(e, defs)


def obligation(hyps, target, defs):
    """A goal of Lean, whole: (facts, target, the text for the screen)."""
    facts = []
    for h in hyps:
        name, _, said = h.partition(" : ")
        if said == "ES":  # the prestate and the poststate, which Hehner does not name
            if name not in ("s", "s'"):
                raise Unread(f"unknown state {h!r}")
            continue
        facts.append(fact(said, defs))
    target = fact(target, defs)
    if not facts:
        return facts, target, target
    if "⇐" in target:
        raise Unread("a refinement under hypotheses")
    # `∧` binds tighter than `⇒`, so an implication among the facts needs parentheses.
    lines = [f"({f})" if "⇒" in f else f for f in facts]
    return facts, target, "\n".join(["  " + lines[0]] + ["∧ " + f for f in lines[1:]] + ["⇒ " + target])


def stand_in(e, defs):
    """For a specification with no refinement yet: `z:= E` when it says `z′ = E`."""
    e = unfold(e, defs, ())
    while e[:2] == ("bin", "⇒"):
        e = e[3]
    if e[:3] == ("bin", "=", ("var", "z′")):
        return ("bin", ":=", ("var", "z"), e[3])
    raise Unread(f"no stand-in for {write(e)}")


OPEN = "-- NOT REFINED YET: ^ stands in"


def program(refs, defs):
    """The interpreter's program for a step, and the line of each declaration."""
    out, line = [], {}
    names = [lhs for _, lhs, _ in refs]
    for decl, lhs, body in refs:
        name = lhs[1] if lhs[0] == "name" else None
        # The interpreter needs one name for each refinement. The first line of the
        # program has a name of its own when its specification has none, or is `T` again.
        if name is None or (body and body[:3] == ("bin", ".", ("bin", ":=", ("var", "z"), ("num", "1")))
                            and names.count(lhs) > 1):
            name = "Start"
        meaning = defs[name] if name in defs else lhs
        out.append(f"-- {name} is  {write(unfold(meaning, defs, () if name == 'T' else ('T',)))}")
        line.setdefault(decl, len(out) + 1)
        text = write(body, 0, True) if body else f"{write(stand_in(lhs, defs), 0, True)}   {OPEN}"
        out += [f"{name} ⇐ {text}", ""]
    heads = [l.split(" ⇐ ")[0] for l in out if " ⇐ " in l and not l.startswith("--")]
    if len(set(heads)) != len(heads):
        raise Unread(f"a name with two refinements: {heads}")
    return "\n".join(out), line
