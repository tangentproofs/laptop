# ampheck-web — the three panes

A window over the Ampheck kernel: the **proof**, the **context** and the
**suggestions**, as the [Netty
document](https://www.cs.toronto.edu/~naiman/Netty_document.pdf) describes
them. It is a small TypeScript client and a small Node server, and it decides
nothing about a proof: the document model, the law matching, the suggestions,
the zoom stack and what a proof proves are all `Ampheck/` in Lean, reached
through `lake exe ampheck --serve`.

> Ampheck is inspired by Netty, the calculational prover's assistant designed by Eric Hehner, Robert Will, Lev Naiman, David Kordalewski and others at the University of Toronto (named for Netty van Gasteren); see [the Netty document](https://www.cs.toronto.edu/~hehner/Netty.pdf).

```text
browser  ──POST /api──▶  node dist/server.js  ──stdin/stdout──▶  lake exe ampheck --serve
   ▲                                                                      │
   └────────────────── one JSON answer: the whole session ◀───────────────┘
```

A click is one line of the kernel's own script language — a suggestion is
`apply #N`, a line number is `focus N`, a part of the line before the focus is
`zoom` and the name the kernel gave that part (`N` for a main operand, `S:L` for
a run of them), the next line typed in is `direct = …` — so anything the window
can do, a script can do, and every change still goes through `Ampheck.Doc.step`.
The client does not compose a part's name: the answer carries it
(`LineView.zooms`), so a click cannot mean a different part from the one a
suggestion's site or a script zoom means. A suggestion carries the part it
rewrites in that same shape (`SuggestionView.site`), which is what lets pointing
at one light up that very part of the line.

## Running it

```bash
export PATH="$HOME/.elan/bin:$PATH"   # so that the server can run `lake`
lake build ampheck                      # a few seconds

cd ampheck-web
npm install                           # typescript and @types/node, nothing else
npm run serve                         # compile, then listen on 127.0.0.1:4173
```

Then open <http://127.0.0.1:4173/>. `npm run build` compiles without starting
the server, `npm start` starts it without compiling, and `npm run check` type
checks both halves. The server listens on the loopback interface only.

| variable | what it does | default |
| --- | --- | --- |
| `AMPHECK_PORT` | the port | `4173` |
| `AMPHECK_HOST` | the interface | `127.0.0.1` |
| `AMPHECK_CMD` | how to start the kernel | `lake exe ampheck --serve` |
| `AMPHECK_CWD` | where to start it | the repository root |

`AMPHECK_CMD` is how to add law files or skip `lake`:
`AMPHECK_CMD='.lake/build/bin/ampheck --serve --laws=my.laws'`.

## Using it

Program calculations declare their state before starting, for example
`state a, b, c: int`. The kernel supplies `assignment`, `ok`, and
`substitution law`; named specifications use `definition of NAME`.
`apply arithmetic : = EXPRESSION` checks polynomial arithmetic, and
`apply binary algebra : = EXPRESSION` checks boolean truth tables. These
decisions need an explicit target; they do not enumerate suggestions. A truth
table cannot treat integer state variables as booleans.

The Ex121 examples except (j), plus Ex136(a/b) and Ex137(a/b), load with checked
steps and are also re-proved in Lean. Ex121(j) has a checked Lean proof but needs
interactive zooms ([#113](https://github.com/tangentproofs/laptop/issues/113)).
Coverage of #55 is partial: the web Ex139 equality is false
over its declared natural state ([#108](https://github.com/tangentproofs/laptop/issues/108)),
and Ex140 needs summation/range syntax
([#109](https://github.com/tangentproofs/laptop/issues/109)). Both remain FAIL;
inspection loads may show gaps, but passing examples use strict `apply` only.

* **tutorial** opens eight short guided lessons in these same panes (also at
  `/ampheck/#tutorial`, or `#tutorial-N` for lesson N): the panes and what a
  proof proves, taking a suggestion, choosing among suggestions, filling in a law
  variable, zooming in and out, the context, laws with a condition, and the
  book's Law of Portation (aPToP §1.0.1). Each lesson starts its proof with the
  kernel's own `start`; a step counts only when the state the kernel sends back
  says it was taken, and the thing to click next pulses. Progress is kept in the
  browser's localStorage (`ampheck-tutorial-v1`). The lessons live in
  `src/tutorial.ts`; `scripts/tutorial-e2e.mjs` plays all of them in a browser
  against a running server (it needs Playwright, which is not a dependency).
  The server has one kernel session, so a lesson replaces whatever proof was open.
* **demonstration…** replays one of the kernel's demonstrations —
  `portation` is the document's own first example, `discharge` zooms in and
  uses the context, `gap` leaves a gap and then closes it, `minimize` applies a
  law to a part of a line, `segment` applies one to a contiguous run of an
  association, `segfold` reaches the same line by zooming into that run, and
  `fold` and `merge` show the display collapses. **new** starts again with the
  same laws.
* **A click on a suggestion** writes that line. Greyed suggestions are the
  ones whose match left a law variable unconstrained; the kernel will not
  apply those, and says which variable it is.
* **Pointing at a suggestion** lights up the part of the line before the focus
  that it would rewrite: the whole formula, one main operand, or a run of them
  with the operators between — and, for a run, its dashed button below the line
  as well. The site comes from the kernel (`SuggestionView.site`) under the same
  name a zoom target carries, so what lights up is exactly the part a click there
  would open. Reaching a suggestion with the keyboard lights it the same way, and
  leaving it clears it.
* **A click on a subexpression** of the last line zooms in to it, which opens
  a subproof with its own direction and its own context. **zoom out** (`o`)
  closes it and puts the result back in the line it came from.
* **A click on a run** — the dashed buttons on the `runs:` line under an
  association of three or more operands — zooms in to that contiguous *segment*
  of it, which the document reads as a part of the line just as it reads a single
  operand: `y ∧ y` inside `x ∧ y ∧ y ∧ z` is a level of its own, and zooming out
  splices it back where it stood. A run has no place of its own in the line to be
  clicked, which is why it is offered below it.
* **A click on a line number** moves the focus there. Any line of an open level
  will do: the kernel closes the subproofs below it, as zooming out would. A
  greyed number is a line of a subproof that has already been zoomed out of,
  which a click cannot re-open.
  Typing a line in the box at the focus is direct entry: it leaves a
  gap, marked `!`, until a suggestion that writes exactly that line closes it.
* **save** writes the proof file the kernel's `save` writes, and **load**
  reads one back. **panes: lines / panes: text** switches between the drawn
  panes and the same three panes as `lake exe ampheck` prints them.
* Keys: `0`–`9` take that suggestion, `u` undoes, `o` zooms out, `Enter` puts
  the cursor in the direct-entry box.

Expressions are the boolean and number fragment of aPToP, in the kernel's own
notation (`lake exe ampheck --help` gives the ASCII spellings: `~ /\ \/ => <=
== ==> <== =< >= != T F`).

## What is where

```text
src/protocol.ts   the shapes Ampheck/Api.lean writes: a line, a suggestion, the state
src/kernel.ts     `ampheck --serve` as a child process: number the requests, match the answers
src/server.ts     static files, and POST /api forwarding one request to the kernel
src/client.ts     the three panes, and a click as a line of the script language
public/           index.html, ampheck.css, and public/js/ from the compiler
```

`npm run build` writes `dist/` (the server) and `public/js/` (the client);
neither is checked in.

## What it does not do yet

The kernel's own residuals are listed in `.sci/netty-plan.md` and are visible
here: a law applies to the whole line, to each of its main operands and to each
contiguous run of them, but not to deeper subterms — those are reached by zooming
in. A closed subproof cannot be re-opened. There is no ML ranking of the
suggestions, no VS Code webview, and no editing of law files from the window —
laws are files, and `AMPHECK_CMD` is how to add one.

Matching is modulo associativity, symmetry and the identity element, so the
suggestion list is long: a law reads a line every way those three allow, and each
way is a suggestion of its own. The kernel *ranks* it (`Doc.rank`) and the window
draws that order without re-sorting, so `apply #N` and the keys `0`–`9` are the
ranked positions. The order is: the ones that can be taken before the greyed ones
that leave a law variable free; then, among the greyed ones, the fewest free
variables; then the shorter line a step writes, so a fold comes before the padding
of the same law; then the place it rewrites — the whole line, a single operand, the
shorter runs of operands; and last the law file's own order, which is the part of
it you write yourself.

The shorter line comes ahead of the place on purpose: a fold that only a run of
operands can make would otherwise sit behind every rearrangement of the whole
line. On `x ∧ y ∧ y ∧ z` that fold is the third of 227 suggestions; with the place
first it was the 124th.

The document's two display collapses *are* done, in the kernel: a subproof that
is a single law application is drawn as its parent line with the law's name
moved up onto it, and two zoom-ins matched by two zoom-outs are drawn as one
zoom step. They arrive here as `state.lines` — the lines a collapse hides are
simply not in the answer, and a line it lifts arrives with a smaller `depth` —
so the window draws them without knowing they exist. The `fold` and `merge`
demonstrations show each of them.
