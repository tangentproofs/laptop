# Storyboard: fast exponentiation, step by step

Source: Hehner, FMSD lecture 12, slides 1-56, and slide 87 for the end. Data: `hehner-fast-exp.steps.json`.

Length: 536 seconds (8.9 minutes), 36 beats in 8 scenes. The narration for each beat is in the JSON.

The video is about the program and Hehner's method. It shows no Lean. The aPToP interpreter runs each program, Ampheck proves each refinement, and the last program is compiled to b4.

## Layout

- **Left:** the program (`code`), as the aPToP interpreter reads it. The new line is bright. Each `--` line says which specification a name stands for.
- **Right, top:** "To refine" (`holes`) and "To prove" (`goals`). An item to prove is the start of an Ampheck calculation (`text`), as far as the step has come. `lines` says how many lines of how many.
- **Right, bottom:** the interpreter run (`run`), like a terminal.
- An item keeps its id until it closes. So it can fade in, change in place, and fade out (`diff`).
- When a proof closes, the rest of its calculation appears line by line (`proofs`). Each line has the reason for the next step on its right. The mark "checked by law" is Ampheck's own answer.
- Some lines of the time proofs are long (s32, s33: about 110 characters). Let the calculation use the whole width there, and zoom to the last lines.
- When both lists are empty, show "Nothing open". This occurs first at s10.
- A line with `NOT REFINED YET` is not part of the solution. The power operator stands in for a specification that has no refinement yet, so that the step can run. Give it another colour.

The blocks below are copied from the JSON, with the first run of each step. `scripts/test_fastexp_steps.py` checks that they agree.

## Scene 1: The problem

Beats s01-s04, slides 1-8, 0:00 to 1:02.

Introduce the panels. Left: the program. Right: the open obligations, then the run. The first program already gives 1024, but only because `^` stands in for the missing part. Show that line in another colour: it is not a solution.

### s01: The problem (slides 1-2, 22 s)

New in the program:

```
Z ⇐ z:= x^y   -- NOT REFINED YET: ^ stands in
```

- To refine (`refineZ`):

```
z′ = x^y
```

Run:

```
$ interp --x=2 --y=10 s01.aptop
x = 2, y = 10, z = 1024
```

### s02: Start the accumulator at 1 (slides 3-4, 18 s)

New in the program:

```
Z ⇐ z:= 1. P
P ⇐ z:= z×x^y   -- NOT REFINED YET: ^ stands in
```

- To refine (`refineP`):

```
z′ = z×x^y
```

- To prove (`refineZ.proof`):

```
    Z ⟸ z:= 1. P
```

Run:

```
$ interp --x=2 --y=10 s02.aptop
x = 2, y = 10, z = 1024
```

### s03: Proof: the substitution law (slides 5-6, 13 s)

The program does not change.

- To refine (`refineP`):

```
z′ = z×x^y
```

- To prove (`refineZ.proof`):

```
    Z ⟸ z:= 1. P                                    definition of P
=   Z ⟸ z:= 1. z′ = z×x^y                           substitution law
=   Z ⇐ z′ = 1×x^y
```

Run:

```
$ interp --x=2 --y=10 s03.aptop
x = 2, y = 10, z = 1024
```

### s04: One is the identity for times (slides 7-8, 9 s)

The program does not change.

- To refine (`refineP`):

```
z′ = z×x^y
```

- Proved (`Z refinement 1`, 5 steps, 5 checked by law):

```
    Z ⟸ z:= 1. P                                    definition of P
=   Z ⟸ z:= 1. z′ = z×x^y                           substitution law
=   Z ⇐ z′ = 1×x^y                                  arithmetic
=   Z ⇐ z′ = x^y                                    definition of Z
=   Z ⇐ Z                                           reflexive
=   ⊤
```

Run:

```
$ interp --x=2 --y=10 s04.aptop
x = 2, y = 10, z = 1024
```

## Scene 2: The simple program

Beats s05-s10, slides 9-28, 1:02 to 2:35.

On the slides, the proof lines appear and then disappear. Here they are calculations that open, grow and close. At s08 the last stand-in goes away: from then on `y` ends at 0, because the program does the work. End with nothing open: correct, but slow.

### s05: Refine P: test for zero (slides 9-12, 15 s)

New in the program:

```
P ⇐ if y=0 then ok else PosP fi
PosP ⇐ z:= z×x^y   -- NOT REFINED YET: ^ stands in
```

- To refine (`refinePosP`):

```
y>0 ⇒ z′ = z×x^y
```

- To prove (`refineP.proof.zero`):

```
    P ⇐ y = 0 ∧ ok
```

- To prove (`refineP.proof.positive`):

```
    P ⇐ ¬y = 0 ∧ PosP
```

Run:

```
$ interp --x=2 --y=10 s05.aptop
x = 2, y = 10, z = 1024
```

### s06: Proof of the zero case (slides 13-16, 13 s)

The program does not change.

- To refine (`refinePosP`):

```
y>0 ⇒ z′ = z×x^y
```

- To prove (`refineP.proof.zero`):

```
    P ⇐ y = 0 ∧ ok                                                      definition of P, ok
=   z′ = z×x^y ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)            context
=   z = z×x^y ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)             context
=   z = z×x^0 ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)
```

- To prove (`refineP.proof.positive`):

```
    P ⇐ ¬y = 0 ∧ PosP
```

Run:

```
$ interp --x=2 --y=10 s06.aptop
x = 2, y = 10, z = 1024
```

### s07: Both cases close (slides 17-18, 14 s)

The program does not change.

- To refine (`refinePosP`):

```
y>0 ⇒ z′ = z×x^y
```

- Proved (`P zero`, 6 steps, 6 checked by law):

```
    P ⇐ y = 0 ∧ ok                                                      definition of P, ok
=   z′ = z×x^y ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)            context
=   z = z×x^y ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)             context
=   z = z×x^0 ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)             power zero
=   z = z×1 ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)               arithmetic
=   ⊤ ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)                     base
=   ⊤
```

- Proved (`P positive`, 5 steps, 5 checked by law):

```
    P ⇐ ¬y = 0 ∧ PosP                               positive
=   P ⇐ y > 0 ∧ PosP                                definition of PosP
=   P ⇐ y > 0 ∧ (y > 0 ⇒ z′ = z×x^y)                discharge
=   P ⇐ y > 0 ∧ z′ = z×x^y                          definition of P
=   P ⇐ y > 0 ∧ P                                   specialization
=   ⊤
```

- Proved (`P 1`, 4 steps, 4 checked by law):

```
    P ⇐ if y = 0 then ok else PosP fi               refinement by cases
=   (P ⇐ y = 0 ∧ ok) ∧ (P ⇐ ¬y = 0 ∧ PosP)          P zero
=   ⊤ ∧ (P ⇐ ¬y = 0 ∧ PosP)                         P positive
=   ⊤ ∧ ⊤                                           identity
=   ⊤
```

Run:

```
$ interp --x=2 --y=10 s07.aptop
x = 2, y = 10, z = 1024
```

### s08: Multiply in one factor (slides 19-22, 20 s)

New in the program:

```
PosP ⇐ z:= z×x. y:= y-1. P
```

- To prove (`refinePosP.proof`):

```
    PosP ⟸ z:= z×x. y:= y–1. P
```

Run:

```
$ interp --x=2 --y=10 s08.aptop
x = 2, y = 0, z = 1024
```

### s09: Proof: substitute twice (slides 23-25, 15 s)

The program does not change.

- To prove (`refinePosP.proof`):

```
    PosP ⟸ z:= z×x. y:= y–1. P                                          definition of P
=   PosP ⟸ z:= z×x. y:= y–1. z′ = z×x^y                                 substitution law
=   PosP ⟸ z:= z×x. y–1: nat ∧ z′ = z×x^(y–1)                           substitution law
=   PosP ⇐ y–1: nat ∧ z′ = z×x×x^(y–1)                                  definition of PosP
=   (y > 0 ⇒ z′ = z×x^y) ⇐ y–1: nat ∧ z′ = z×x×x^(y–1)                  portation
=   z′ = z×x^y ⇐ y > 0 ∧ (y–1: nat ∧ z′ = z×x×x^(y–1))
```

Run:

```
$ interp --x=2 --y=10 s09.aptop
x = 2, y = 0, z = 1024
```

### s10: Correct, but slow (slides 26-28, 16 s)

The program does not change.

- Proved (`PosP 1`, 7 steps, 7 checked by law):

```
    PosP ⟸ z:= z×x. y:= y–1. P                                          definition of P
=   PosP ⟸ z:= z×x. y:= y–1. z′ = z×x^y                                 substitution law
=   PosP ⟸ z:= z×x. y–1: nat ∧ z′ = z×x^(y–1)                           substitution law
=   PosP ⇐ y–1: nat ∧ z′ = z×x×x^(y–1)                                  definition of PosP
=   (y > 0 ⇒ z′ = z×x^y) ⇐ y–1: nat ∧ z′ = z×x×x^(y–1)                  portation
=   z′ = z×x^y ⇐ y > 0 ∧ (y–1: nat ∧ z′ = z×x×x^(y–1))                  power
=   z′ = z×x^y ⇐ y > 0 ∧ (y–1: nat ∧ z′ = z×x^y)                        specialization
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s10.aptop
x = 2, y = 0, z = 1024
```

**Ampheck catches:** (1) Hehner says that the else part is "so direct I won't write it". Ampheck needs the law `positive`: a natural number that is not zero is positive. (2) "Law of Exponents" on slide 26 needs `y>0`, because `y-1` must be natural.

## Scene 3: Cut y in half

Beats s11-s17, slides 29-37, 2:35 to 3:58.

Strike out the old refinement of the positive case and write the split below it. The specification does not move. Nothing was open, and this one change opens four items. The stand-ins come back, and go away again at s16.

### s11: Split into even and odd (slides 29-29, 15 s)

New in the program:

```
PosP ⇐ if even y then EvenPosP else OddP fi
EvenPosP ⇐ z:= z×x^y   -- NOT REFINED YET: ^ stands in
OddP ⇐ z:= z×x^y   -- NOT REFINED YET: ^ stands in
```

- To refine (`refineEvenPosP`):

```
even y ∧ y>0 ⇒ z′ = z×x^y
```

- To refine (`refineOddP`):

```
odd y ⇒ z′ = z×x^y
```

- To prove (`refinePosP'.proof.even`):

```
    PosP ⇐ even y ∧ EvenPosP
```

- To prove (`refinePosP'.proof.odd`):

```
    PosP ⇐ ¬even y ∧ OddP
```

Run:

```
$ interp --x=2 --y=10 s11.aptop
x = 2, y = 10, z = 1024
```

### s12: The split is correct (slides 29-29, 10 s)

The program does not change.

- To refine (`refineEvenPosP`):

```
even y ∧ y>0 ⇒ z′ = z×x^y
```

- To refine (`refineOddP`):

```
odd y ⇒ z′ = z×x^y
```

- Proved (`PosP even`, 4 steps, 4 checked by law):

```
    PosP ⇐ even y ∧ EvenPosP                                            definition of PosP, definition of EvenPosP
=   (y > 0 ⇒ z′ = z×x^y) ⇐ even y ∧ (even y ∧ y > 0 ⇒ z′ = z×x^y)       portation
=   z′ = z×x^y ⇐ even y ∧ (even y ∧ y > 0 ⇒ z′ = z×x^y) ∧ y > 0         discharge
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ z′ = z×x^y                            specialization
=   ⊤
```

- Proved (`PosP odd`, 5 steps, 5 checked by law):

```
    PosP ⇐ ¬even y ∧ OddP                                               not even
=   PosP ⇐ odd y ∧ OddP                                                 definition of PosP, definition of OddP
=   (y > 0 ⇒ z′ = z×x^y) ⇐ odd y ∧ (odd y ⇒ z′ = z×x^y)                 discharge
=   (y > 0 ⇒ z′ = z×x^y) ⇐ odd y ∧ z′ = z×x^y                           portation
=   z′ = z×x^y ⇐ y > 0 ∧ (odd y ∧ z′ = z×x^y)                           specialization
=   ⊤
```

- Proved (`PosP refinement 1`, 4 steps, 4 checked by law):

```
    PosP ⇐ if even y then EvenPosP else OddP fi                         refinement by cases
=   (PosP ⇐ even y ∧ EvenPosP) ∧ (PosP ⇐ ¬even y ∧ OddP)                PosP even
=   ⊤ ∧ (PosP ⇐ ¬even y ∧ OddP)                                         PosP odd
=   ⊤ ∧ ⊤                                                               identity
=   ⊤
```

Run:

```
$ interp --x=2 --y=10 s12.aptop
x = 2, y = 10, z = 1024
```

### s13: Even: square x, halve y (slides 30-30, 11 s)

New in the program:

```
EvenPosP ⇐ x:= x×x. y:= y div 2. P
```

- To refine (`refineOddP`):

```
odd y ⇒ z′ = z×x^y
```

- To prove (`refineEvenPosP.proof`):

```
    EvenPosP ⟸ x:= x×x. y:= y div 2. P
```

Run:

```
$ interp --x=2 --y=10 s13.aptop
x = 4, y = 5, z = 1024
```

### s14: Proof: substitute twice (slides 31-33, 13 s)

The program does not change.

- To refine (`refineOddP`):

```
odd y ⇒ z′ = z×x^y
```

- To prove (`refineEvenPosP.proof`):

```
    EvenPosP ⟸ x:= x×x. y:= y div 2. P                                  definition of P
=   EvenPosP ⟸ x:= x×x. y:= y div 2. z′ = z×x^y                         substitution law
=   EvenPosP ⟸ x:= x×x. z′ = z×x^(y div 2)                              substitution law
=   EvenPosP ⇐ z′ = z×(x×x)^(y div 2)                                   definition of EvenPosP
=   (even y ∧ y > 0 ⇒ z′ = z×x^y) ⇐ z′ = z×(x×x)^(y div 2)              portation
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ z′ = z×(x×x)^(y div 2)
```

Run:

```
$ interp --x=2 --y=10 s14.aptop
x = 4, y = 5, z = 1024
```

### s15: The even case closes (slides 34-35, 14 s)

The program does not change.

- To refine (`refineOddP`):

```
odd y ⇒ z′ = z×x^y
```

- Proved (`EvenPosP 1`, 7 steps, 7 checked by law):

```
    EvenPosP ⟸ x:= x×x. y:= y div 2. P                                  definition of P
=   EvenPosP ⟸ x:= x×x. y:= y div 2. z′ = z×x^y                         substitution law
=   EvenPosP ⟸ x:= x×x. z′ = z×x^(y div 2)                              substitution law
=   EvenPosP ⇐ z′ = z×(x×x)^(y div 2)                                   definition of EvenPosP
=   (even y ∧ y > 0 ⇒ z′ = z×x^y) ⇐ z′ = z×(x×x)^(y div 2)              portation
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ z′ = z×(x×x)^(y div 2)                square
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ z′ = z×x^y                            specialization
=   ⊤
```

Run:

```
$ interp --x=2 --y=10 s15.aptop
x = 4, y = 5, z = 1024
```

### s16: Odd: the same as before (slides 36-37, 9 s)

New in the program:

```
OddP ⇐ z:= z×x. y:= y-1. P
```

- To prove (`refineOddP.proof`):

```
    OddP ⟸ z:= z×x. y:= y–1. P
```

Run:

```
$ interp --x=2 --y=10 s16.aptop
x = 256, y = 0, z = 1024
```

### s17: Correct again, and faster (slides 37-37, 11 s)

The program does not change.

- Proved (`OddP 1`, 8 steps, 8 checked by law):

```
    OddP ⟸ z:= z×x. y:= y–1. P                                          definition of P
=   OddP ⟸ z:= z×x. y:= y–1. z′ = z×x^y                                 substitution law
=   OddP ⟸ z:= z×x. y–1: nat ∧ z′ = z×x^(y–1)                           substitution law
=   OddP ⇐ y–1: nat ∧ z′ = z×x×x^(y–1)                                  definition of OddP
=   (odd y ⇒ z′ = z×x^y) ⇐ y–1: nat ∧ z′ = z×x×x^(y–1)                  portation
=   z′ = z×x^y ⇐ odd y ∧ (y–1: nat ∧ z′ = z×x×x^(y–1))                  odd positive
=   z′ = z×x^y ⇐ odd y ∧ y > 0 ∧ (y–1: nat ∧ z′ = z×x×x^(y–1))          power
=   z′ = z×x^y ⇐ odd y ∧ y > 0 ∧ (y–1: nat ∧ z′ = z×x^y)                specialization
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s17.aptop
x = 256, y = 0, z = 1024
```

**Ampheck catches:** slide 34 gives "Law of Exponents" as the reason for `(x×x)^(y/2) = x^y`. This needs `even y`: for `y=3`, `y div 2` is 1 and the left side is `x^2`. The law `square` has the condition `even y`, and Ampheck finds it in the context. Highlight `even y` in s14.

## Scene 4: Do not throw information away

Beats s18-s23, slides 38-43, 3:58 to 5:18.

Two times, Hehner makes the called specification stronger in words. Each time an obligation opens for the reason that he says aloud. This is the best scene for the obligations panel, so give it space.

### s18: Keep what we know: y is positive (slides 38-39, 21 s)

New in the program:

```
EvenPosP ⇐ x:= x×x. y:= y div 2. PosP
```

- To prove (`refineEvenPosP'.proof`):

```
    EvenPosP ⟸ x:= x×x. y:= y div 2. PosP
```

Run:

```
$ interp --x=2 --y=10 s18.aptop
x = 256, y = 0, z = 1024
```

### s19: Half of an even positive number (slides 39-39, 13 s)

The program does not change.

- Proved (`EvenPosP 2`, 9 steps, 9 checked by law):

```
    EvenPosP ⟸ x:= x×x. y:= y div 2. PosP                               definition of PosP
=   EvenPosP ⟸ x:= x×x. y:= y div 2. y > 0 ⇒ z′ = z×x^y                 substitution law
=   EvenPosP ⟸ x:= x×x. y div 2 > 0 ⇒ z′ = z×x^(y div 2)                substitution law
=   EvenPosP ⇐ (y div 2 > 0 ⇒ z′ = z×(x×x)^(y div 2))                   definition of EvenPosP
=   (even y ∧ y > 0 ⇒ z′ = z×x^y) ⇐ (y div 2 > 0 ⇒ z′ = z×(x×x)^(y div 2))    portation
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ (y div 2 > 0 ⇒ z′ = z×(x×x)^(y div 2))      half
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ (y > 0 ⇒ z′ = z×(x×x)^(y div 2))      discharge
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ z′ = z×(x×x)^(y div 2)                square
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ z′ = z×x^y                            specialization
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s19.aptop
x = 256, y = 0, z = 1024
```

### s20: Keep what we know: y becomes even (slides 40-40, 17 s)

New in the program:

```
OddP ⇐ z:= z×x. y:= y-1. EvenP
EvenP ⇐ z:= z×x^y   -- NOT REFINED YET: ^ stands in
```

- To refine (`refineEvenP`):

```
even y ⇒ z′ = z×x^y
```

- To prove (`refineOddP'.proof`):

```
    OddP ⟸ z:= z×x. y:= y–1. EvenP
```

Run:

```
$ interp --x=2 --y=10 s20.aptop
x = 4, y = 4, z = 1024
```

### s21: One problem not solved yet (slides 41-41, 10 s)

The program does not change.

- To refine (`refineEvenP`):

```
even y ⇒ z′ = z×x^y
```

- Proved (`OddP refinement 1`, 10 steps, 10 checked by law):

```
    OddP ⟸ z:= z×x. y:= y–1. EvenP                                      definition of EvenP
=   OddP ⟸ z:= z×x. y:= y–1. even y ⇒ z′ = z×x^y                        substitution law
=   OddP ⟸ z:= z×x. y–1: nat ∧ (even (y–1) ⇒ z′ = z×x^(y–1))            substitution law
=   OddP ⇐ y–1: nat ∧ (even (y–1) ⇒ z′ = z×x×x^(y–1))                   odd less one
=   OddP ⇐ y–1: nat ∧ (odd y ⇒ z′ = z×x×x^(y–1))                        definition of OddP
=   (odd y ⇒ z′ = z×x^y) ⇐ y–1: nat ∧ (odd y ⇒ z′ = z×x×x^(y–1))        portation
=   z′ = z×x^y ⇐ y–1: nat ∧ (odd y ⇒ z′ = z×x×x^(y–1)) ∧ odd y          discharge
=   z′ = z×x^y ⇐ y–1: nat ∧ (odd y ∧ z′ = z×x×x^(y–1))                  odd positive
=   z′ = z×x^y ⇐ y–1: nat ∧ (odd y ∧ y > 0 ∧ z′ = z×x×x^(y–1))          power
=   z′ = z×x^y ⇐ y–1: nat ∧ (odd y ∧ y > 0 ∧ z′ = z×x^y)                specialization
=   ⊤
```

Run:

```
$ interp --x=2 --y=10 s21.aptop
x = 4, y = 4, z = 1024
```

### s22: Even: test for zero (slides 42-43, 12 s)

New in the program:

```
EvenP ⇐ if y=0 then ok else EvenPosP fi
```

- To prove (`refineEvenP.proof.zero`):

```
    EvenP ⇐ y = 0 ∧ ok
```

- To prove (`refineEvenP.proof.positive`):

```
    EvenP ⇐ ¬y = 0 ∧ EvenPosP
```

Run:

```
$ interp --x=2 --y=10 s22.aptop
x = 256, y = 0, z = 1024
```

### s23: Nothing open (slides 43-43, 7 s)

The program does not change.

- Proved (`EvenP zero`, 5 steps, 5 checked by law):

```
    EvenP ⇐ y = 0 ∧ ok                              definition of EvenP
=   (even y ⇒ z′ = z×x^y) ⇐ y = 0 ∧ ok              definition of P
=   (even y ⇒ P) ⇐ y = 0 ∧ ok                       portation
=   P ⇐ even y ∧ (y = 0 ∧ ok)                       specialization
⇐   P ⇐ y = 0 ∧ ok                                  P zero
=   ⊤
```

- Proved (`EvenP positive`, 5 steps, 5 checked by law):

```
    EvenP ⇐ ¬y = 0 ∧ EvenPosP                                           positive
=   EvenP ⇐ y > 0 ∧ EvenPosP                                            definition of EvenP, definition of EvenPosP
=   (even y ⇒ z′ = z×x^y) ⇐ y > 0 ∧ (even y ∧ y > 0 ⇒ z′ = z×x^y)       portation
=   z′ = z×x^y ⇐ even y ∧ (y > 0 ∧ (even y ∧ y > 0 ⇒ z′ = z×x^y))       discharge
=   z′ = z×x^y ⇐ even y ∧ y > 0 ∧ z′ = z×x^y                            specialization
=   ⊤
```

- Proved (`EvenP refinement 1`, 4 steps, 4 checked by law):

```
    EvenP ⇐ if y = 0 then ok else EvenPosP fi                           refinement by cases
=   (EvenP ⇐ y = 0 ∧ ok) ∧ (EvenP ⇐ ¬y = 0 ∧ EvenPosP)                  EvenP zero
=   ⊤ ∧ (EvenP ⇐ ¬y = 0 ∧ EvenPosP)                                     EvenP positive
=   ⊤ ∧ ⊤                                                               identity
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s23.aptop
x = 256, y = 0, z = 1024
```

**Ampheck catches:** the two spoken arguments, "half of it is at least 1" and "subtract 1 and it is even", become two steps, by the laws `half` and `odd less one`. Also, when Hehner asks "have we already - no", the panel shows the answer: one specification is still to refine.

## Scene 5: A better first test, and the flow charts

Beats s24-s26, slides 44-50, 5:18 to 6:02.

Replace the first test. Then show the flow charts of slides 46-50 as they change, with nothing open.

### s24: A better first test (slides 44-45, 14 s)

New in the program:

```
P ⇐ if even y then EvenP else OddP fi
```

- To prove (`refineP'.proof.even`):

```
    P ⇐ even y ∧ EvenP
```

- To prove (`refineP'.proof.odd`):

```
    P ⇐ ¬even y ∧ OddP
```

Run:

```
$ interp --x=2 --y=10 s24.aptop
x = 256, y = 0, z = 1024
```

### s25: The fast program (slides 45-45, 8 s)

The program does not change.

- Proved (`P even`, 4 steps, 4 checked by law):

```
    P ⇐ even y ∧ EvenP                              definition of EvenP
=   P ⇐ even y ∧ (even y ⇒ z′ = z×x^y)              discharge
=   P ⇐ even y ∧ z′ = z×x^y                         definition of P
=   P ⇐ even y ∧ P                                  specialization
=   ⊤
```

- Proved (`P odd`, 5 steps, 5 checked by law):

```
    P ⇐ ¬even y ∧ OddP                              not even
=   P ⇐ odd y ∧ OddP                                definition of OddP
=   P ⇐ odd y ∧ (odd y ⇒ z′ = z×x^y)                discharge
=   P ⇐ odd y ∧ z′ = z×x^y                          definition of P
=   P ⇐ odd y ∧ P                                   specialization
=   ⊤
```

- Proved (`P refinement 1`, 4 steps, 4 checked by law):

```
    P ⇐ if even y then EvenP else OddP fi           refinement by cases
=   (P ⇐ even y ∧ EvenP) ∧ (P ⇐ ¬even y ∧ OddP)     P even
=   ⊤ ∧ (P ⇐ ¬even y ∧ OddP)                        P odd
=   ⊤ ∧ ⊤                                           identity
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s25.aptop
x = 256, y = 0, z = 1024
```

### s26: Loops turned inside out (slides 46-50, 22 s)

The program does not change.

Nothing open.

Run:

```
$ interp --x=2 --y=10 s26.aptop
x = 256, y = 0, z = 1024
```

**Ampheck does not catch:** why this test is better. That is an argument about probability, and nothing here proves it.

## Scene 6: Add time

Beats s27-s29, slides 51-55, 6:02 to 6:51.

Insert `t:= t+1` in the program. The old proof opens again and closes at once, and `t` appears in the run. Then run the program for `y` from 0 to 999 and show the table.

### s27: Add the time variable (slides 51-51, 16 s)

New in the program:

```
EvenPosP ⇐ x:= x×x. y:= y div 2. t:= t+1. PosP
```

- To prove (`refineEvenPosP''.proof`):

```
    EvenPosP ⟸ x:= x×x. y:= y div 2. t:= t+1. PosP
```

Run:

```
$ interp --x=2 --y=10 s27.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s28: The result does not depend on time (slides 51-51, 8 s)

The program does not change.

- Proved (`EvenPosP refinement 1`, 4 steps, 4 checked by law):

```
    EvenPosP ⟸ x:= x×x. y:= y div 2. t:= t+1. PosP                      definition of PosP
=   EvenPosP ⟸ x:= x×x. y:= y div 2. t:= t+1. y > 0 ⇒ z′ = z×x^y        substitution law
=   EvenPosP ⟸ x:= x×x. y:= y div 2. y > 0 ⇒ z′ = z×x^y                 definition of PosP
=   EvenPosP ⟸ x:= x×x. y:= y div 2. PosP                               EvenPosP 2
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s28.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s29: Measure the time (slides 52-55, 25 s)

New in the program:

```
times:= []. agrees:= ⊤.
for n:= 0;..m do
  x:= 1. y:= n. t:= 0. Z.
  if n<19 then times:= times+[t] fi.
  agrees:= agrees ∧ (n=0 ∨ t=floor (log n))
od
```

Nothing open.

Run:

```
$ interp --m=1000 --fuel=5000 s29.aptop
m = 1000, z = 1, y = 0, x = 1, t = 9, times = [0; 0; 1; 1; 2; 2; 2; 2; 3; 3; 3; 3; 3; 3; 3; 3; 4; 4; 4], agrees = ⊤, n = 0
```

**Say this honestly:** the table and the exact time are the result of runs (`y` up to 999). They are not proved. "P is refined by P" is also a correct refinement and it never stops, so time is what excludes that program.

## Scene 7: Prove the time bound

Beats s30-s34, slides 56-56, 6:51 to 8:14.

Hehner leaves these proofs to the viewer. Open six obligations, close four, and stop on the two that matter. Then join the result and the time, with nothing open.

### s30: Bound the time by log y (slides 56-56, 20 s)

New in the program:

```
Start ⇐ z:= 1. Time
Time ⇐ if even y then EvenT else OddT fi
EvenT ⇐ if y=0 then ok else EvenPosT fi
OddT ⇐ z:= z×x. y:= y-1. EvenT
EvenPosT ⇐ x:= x×x. y:= y div 2. t:= t+1. PosT
PosT ⇐ if even y then EvenPosT else OddT fi
```

- To prove (`timeZ.proof`):

```
    Start ⟸ z:= 1. Time
```

- To prove (`timeP.proof`):

```
    Time ⇐ if even y then EvenT else OddT fi
```

- To prove (`timeEven.proof`):

```
    EvenT ⇐ if y = 0 then ok else EvenPosT fi
```

- To prove (`timeOdd.proof`):

```
    OddT ⟸ z:= z×x. y:= y–1. EvenT
```

- To prove (`timeEvenPos.proof`):

```
    EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. PosT
```

- To prove (`timePos.proof`):

```
    PosT ⇐ if even y then EvenPosT else OddT fi
```

Run:

```
$ interp --x=2 --y=10 s30.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s31: Four are easy (slides 56-56, 9 s)

The program does not change.

- To prove (`timeOdd.proof`):

```
    OddT ⟸ z:= z×x. y:= y–1. EvenT
```

- To prove (`timeEvenPos.proof`):

```
    EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. PosT
```

- Proved (`Start refinement 1`, 4 steps, 4 checked by law):

```
    Start ⟸ z:= 1. Time                                                definition of Time
=   Start ⟸ z:= 1. if y = 0 then t′ = t else t′ ≤ t + log y fi          substitution law
=   Start ⟸ if y = 0 then t′ = t else t′ ≤ t + log y fi                 definition of Time, definition of Start
=   Start ⟸ Start                                                      reflexive
=   ⊤
```

- Proved (`Time even`, 3 steps, 3 checked by law):

```
    Time ⇐ even y ∧ EvenT                           definition of EvenT
=   Time ⇐ even y ∧ (even y ⇒ Time)                 discharge
=   Time ⇐ even y ∧ Time                            specialization
=   ⊤
```

- Proved (`Time odd`, 4 steps, 4 checked by law):

```
    Time ⇐ ¬even y ∧ OddT                           not even
=   Time ⇐ odd y ∧ OddT                             definition of OddT
=   Time ⇐ odd y ∧ (odd y ⇒ Time)                   discharge
=   Time ⇐ odd y ∧ Time                             specialization
=   ⊤
```

- Proved (`Time refinement 1`, 4 steps, 4 checked by law):

```
    Time ⇐ if even y then EvenT else OddT fi        refinement by cases
=   (Time ⇐ even y ∧ EvenT) ∧ (Time ⇐ ¬even y ∧ OddT)    Time even
=   ⊤ ∧ (Time ⇐ ¬even y ∧ OddT)                     Time odd
=   ⊤ ∧ ⊤                                           identity
=   ⊤
```

- Proved (`EvenT zero`, 7 steps, 7 checked by law):

```
    EvenT ⇐ y = 0 ∧ ok                                                                     definition of EvenT
=   (even y ⇒ Time) ⇐ y = 0 ∧ ok                                                           portation
=   Time ⇐ even y ∧ (y = 0 ∧ ok)                                                           specialization
⇐   Time ⇐ y = 0 ∧ ok                                                                      definition of Time, ok
=   if y = 0 then t′ = t else t′ ≤ t + log y fi ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)    context
=   if ⊤ then t′ = t else t′ ≤ t + log y fi ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)        case base
=   t′ = t ⇐ y = 0 ∧ (x′ = x ∧ y′ = y ∧ z′ = z ∧ t′ = t)                                   specialization
=   ⊤
```

- Proved (`EvenT positive`, 5 steps, 5 checked by law):

```
    EvenT ⇐ ¬y = 0 ∧ EvenPosT                                       positive
=   EvenT ⇐ y > 0 ∧ EvenPosT                                        definition of EvenT, definition of EvenPosT
=   (even y ⇒ Time) ⇐ y > 0 ∧ (even y ∧ y > 0 ⇒ Time)               portation
=   Time ⇐ even y ∧ (y > 0 ∧ (even y ∧ y > 0 ⇒ Time))               discharge
=   Time ⇐ even y ∧ y > 0 ∧ Time                                    specialization
=   ⊤
```

- Proved (`EvenT refinement 1`, 4 steps, 4 checked by law):

```
    EvenT ⇐ if y = 0 then ok else EvenPosT fi                       refinement by cases
=   (EvenT ⇐ y = 0 ∧ ok) ∧ (EvenT ⇐ ¬y = 0 ∧ EvenPosT)              EvenT zero
=   ⊤ ∧ (EvenT ⇐ ¬y = 0 ∧ EvenPosT)                                 EvenT positive
=   ⊤ ∧ ⊤                                                           identity
=   ⊤
```

- Proved (`PosT even`, 4 steps, 4 checked by law):

```
    PosT ⇐ even y ∧ EvenPosT                                        definition of PosT, definition of EvenPosT
=   (y > 0 ⇒ Time) ⇐ even y ∧ (even y ∧ y > 0 ⇒ Time)               portation
=   Time ⇐ even y ∧ (even y ∧ y > 0 ⇒ Time) ∧ y > 0                 discharge
=   Time ⇐ even y ∧ y > 0 ∧ Time                                    specialization
=   ⊤
```

- Proved (`PosT odd`, 5 steps, 5 checked by law):

```
    PosT ⇐ ¬even y ∧ OddT                                           not even
=   PosT ⇐ odd y ∧ OddT                                             definition of PosT, definition of OddT
=   (y > 0 ⇒ Time) ⇐ odd y ∧ (odd y ⇒ Time)                         discharge
=   (y > 0 ⇒ Time) ⇐ odd y ∧ Time                                   portation
=   Time ⇐ y > 0 ∧ (odd y ∧ Time)                                   specialization
=   ⊤
```

- Proved (`PosT refinement 1`, 4 steps, 4 checked by law):

```
    PosT ⇐ if even y then EvenPosT else OddT fi                     refinement by cases
=   (PosT ⇐ even y ∧ EvenPosT) ∧ (PosT ⇐ ¬even y ∧ OddT)            PosT even
=   ⊤ ∧ (PosT ⇐ ¬even y ∧ OddT)                                     PosT odd
=   ⊤ ∧ ⊤                                                           identity
=   ⊤
```

Run:

```
$ interp --x=2 --y=10 s31.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s32: What the timing depends on (slides 56-56, 21 s)

The program does not change.

- To prove (`timeOdd.proof`):

```
    OddT ⟸ z:= z×x. y:= y–1. EvenT                                                  definition of EvenT, definition of Time
=   OddT ⟸ z:= z×x. y:= y–1. even y ⇒ if y = 0 then t′ = t else t′ ≤ t + log y fi    substitution law
=   OddT ⟸ z:= z×x. y–1: nat ∧ (even (y–1) ⇒ if y–1 = 0 then t′ = t else t′ ≤ t + log (y–1) fi)    substitution law
=   OddT ⟸ y–1: nat ∧ (even (y–1) ⇒ if y–1 = 0 then t′ = t else t′ ≤ t + log (y–1) fi)    odd less one
=   OddT ⟸ y–1: nat ∧ (odd y ⇒ if y–1 = 0 then t′ = t else t′ ≤ t + log (y–1) fi)    log bound
⇐   OddT ⟸ y–1: nat ∧ (odd y ⇒ t′ ≤ t + log (y–1))
```

- To prove (`timeEvenPos.proof`):

```
    EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. PosT                                  definition of PosT, definition of Time
=   EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. y > 0 ⇒ if y = 0 then t′ = t else t′ ≤ t + log y fi    substitution law
=   EvenPosT ⟸ x:= x×x. y:= y div 2. y > 0 ⇒ if y = 0 then t′ = t+1 else t′ ≤ t+1 + log y fi    substitution law
=   EvenPosT ⟸ x:= x×x. y div 2 > 0 ⇒ if y div 2 = 0 then t′ = t+1 else t′ ≤ t+1 + log (y div 2) fi    substitution law
=   EvenPosT ⟸ (y div 2 > 0 ⇒ if y div 2 = 0 then t′ = t+1 else t′ ≤ t+1 + log (y div 2) fi)    log bound
⇐   EvenPosT ⟸ (y div 2 > 0 ⇒ t′ ≤ t+1 + log (y div 2))                             definition of EvenPosT
=   (even y ∧ y > 0 ⇒ Time) ⇐ (y div 2 > 0 ⇒ t′ ≤ t+1 + log (y div 2))              portation
=   Time ⇐ even y ∧ y > 0 ∧ (y div 2 > 0 ⇒ t′ ≤ t+1 + log (y div 2))                half
=   Time ⇐ even y ∧ y > 0 ∧ (y > 0 ⇒ t′ ≤ t+1 + log (y div 2))                      discharge
=   Time ⇐ even y ∧ y > 0 ∧ t′ ≤ t+1 + log (y div 2)
```

Run:

```
$ interp --x=2 --y=10 s32.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s33: The time bound is proved (slides 56-56, 11 s)

The program does not change.

- Proved (`Time positive`, 5 steps, 5 checked by law):

```
    y > 0 ⇒ (Time = (t′ ≤ t + log y))                                                definition of Time
=   y > 0 ⇒ (if y = 0 then t′ = t else t′ ≤ t + log y fi = (t′ ≤ t + log y))         not zero
=   y > 0 ⇒ (if ⊥ then t′ = t else t′ ≤ t + log y fi = (t′ ≤ t + log y))             case base
=   y > 0 ⇒ ((t′ ≤ t + log y) = (t′ ≤ t + log y))                                    reflexive
=   y > 0 ⇒ ⊤                                                                        base
=   ⊤
```

- Proved (`OddT refinement 1`, 12 steps, 12 checked by law):

```
    OddT ⟸ z:= z×x. y:= y–1. EvenT                                                  definition of EvenT, definition of Time
=   OddT ⟸ z:= z×x. y:= y–1. even y ⇒ if y = 0 then t′ = t else t′ ≤ t + log y fi    substitution law
=   OddT ⟸ z:= z×x. y–1: nat ∧ (even (y–1) ⇒ if y–1 = 0 then t′ = t else t′ ≤ t + log (y–1) fi)    substitution law
=   OddT ⟸ y–1: nat ∧ (even (y–1) ⇒ if y–1 = 0 then t′ = t else t′ ≤ t + log (y–1) fi)    odd less one
=   OddT ⟸ y–1: nat ∧ (odd y ⇒ if y–1 = 0 then t′ = t else t′ ≤ t + log (y–1) fi)    log bound
⇐   OddT ⟸ y–1: nat ∧ (odd y ⇒ t′ ≤ t + log (y–1))                                  log monotonic
⇐   OddT ⟸ y–1: nat ∧ (odd y ⇒ t′ ≤ t + log y)                                      definition of OddT
=   (odd y ⇒ Time) ⇐ y–1: nat ∧ (odd y ⇒ t′ ≤ t + log y)                            portation
=   Time ⇐ y–1: nat ∧ (odd y ⇒ t′ ≤ t + log y) ∧ odd y                              discharge
=   Time ⇐ y–1: nat ∧ (odd y ∧ t′ ≤ t + log y)                                      odd positive
=   Time ⇐ y–1: nat ∧ (odd y ∧ y > 0 ∧ t′ ≤ t + log y)                              Time positive
=   t′ ≤ t + log y ⇐ y–1: nat ∧ (odd y ∧ y > 0 ∧ t′ ≤ t + log y)                    specialization
=   ⊤
```

- Proved (`EvenPosT refinement 1`, 12 steps, 12 checked by law):

```
    EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. PosT                                  definition of PosT, definition of Time
=   EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. y > 0 ⇒ if y = 0 then t′ = t else t′ ≤ t + log y fi    substitution law
=   EvenPosT ⟸ x:= x×x. y:= y div 2. y > 0 ⇒ if y = 0 then t′ = t+1 else t′ ≤ t+1 + log y fi    substitution law
=   EvenPosT ⟸ x:= x×x. y div 2 > 0 ⇒ if y div 2 = 0 then t′ = t+1 else t′ ≤ t+1 + log (y div 2) fi    substitution law
=   EvenPosT ⟸ (y div 2 > 0 ⇒ if y div 2 = 0 then t′ = t+1 else t′ ≤ t+1 + log (y div 2) fi)    log bound
⇐   EvenPosT ⟸ (y div 2 > 0 ⇒ t′ ≤ t+1 + log (y div 2))                             definition of EvenPosT
=   (even y ∧ y > 0 ⇒ Time) ⇐ (y div 2 > 0 ⇒ t′ ≤ t+1 + log (y div 2))              portation
=   Time ⇐ even y ∧ y > 0 ∧ (y div 2 > 0 ⇒ t′ ≤ t+1 + log (y div 2))                half
=   Time ⇐ even y ∧ y > 0 ∧ (y > 0 ⇒ t′ ≤ t+1 + log (y div 2))                      discharge
=   Time ⇐ even y ∧ y > 0 ∧ t′ ≤ t+1 + log (y div 2)                                log half
=   Time ⇐ even y ∧ y > 0 ∧ t′ ≤ t + log y                                          Time positive
=   t′ ≤ t + log y ⇐ even y ∧ y > 0 ∧ t′ ≤ t + log y                                specialization
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s33.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s34: Result and time together (slides 56-56, 22 s)

New in the program:

```
ZT ⇐ z:= 1. PT
PT ⇐ if even y then EvenPT else OddPT fi
EvenPT ⇐ if y=0 then ok else EvenPosPT fi
OddPT ⇐ z:= z×x. y:= y-1. EvenPT
EvenPosPT ⇐ x:= x×x. y:= y div 2. t:= t+1. PosPT
PosPT ⇐ if even y then EvenPosPT else OddPT fi
```

- Proved (`ZT parts`, 2 steps, 2 checked by law):

```
    ZT                                              definition of ZT
=   z′ = x^y ∧ Time                                 definition of Z, definition of Start
=   Z ∧ Start
```

- Proved (`PT parts`, 2 steps, 2 checked by law):

```
    PT                                              definition of PT
=   z′ = z×x^y ∧ Time                               definition of P
=   P ∧ Time
```

- Proved (`ZT refinement 1`, 5 steps, 5 checked by law):

```
    ZT ⟸ z:= 1. PT                                              ZT parts, PT parts
=   Z ∧ Start ⟸ z:= 1. P ∧ Time                                 assignment by parts
=   Z ∧ Start ⇐ (z:= 1. P) ∧ (z:= 1. Time)                      refinement by parts
⇐   (Z ⟸ z:= 1. P) ∧ (Start ⟸ z:= 1. Time)                      Z refinement 1, Start refinement 1
=   ⊤ ∧ ⊤                                                       identity
=   ⊤
```

- Proved (`EvenPT parts`, 3 steps, 3 checked by law):

```
    EvenPT                                          definition of EvenPT
=   even y ⇒ z′ = z×x^y ∧ Time                      distributive
=   (even y ⇒ z′ = z×x^y) ∧ (even y ⇒ Time)         definition of EvenP, definition of EvenT
=   EvenP ∧ EvenT
```

- Proved (`OddPT parts`, 3 steps, 3 checked by law):

```
    OddPT                                           definition of OddPT
=   odd y ⇒ z′ = z×x^y ∧ Time                       distributive
=   (odd y ⇒ z′ = z×x^y) ∧ (odd y ⇒ Time)           definition of OddP, definition of OddT
=   OddP ∧ OddT
```

- Proved (`PT refinement 1`, 4 steps, 4 checked by law):

```
    PT ⇐ if even y then EvenPT else OddPT fi                    PT parts, EvenPT parts, OddPT parts
=   P ∧ Time ⇐ if even y then EvenP ∧ EvenT else OddP ∧ OddT fi    refinement by parts
⇐   (P ⇐ if even y then EvenP else OddP fi) ∧ (Time ⇐ if even y then EvenT else OddT fi)    P refinement 1, Time refinement 1
=   ⊤ ∧ ⊤                                                       identity
=   ⊤
```

- Proved (`EvenPosPT parts`, 3 steps, 3 checked by law):

```
    EvenPosPT                                                   definition of EvenPosPT
=   even y ∧ y > 0 ⇒ z′ = z×x^y ∧ Time                          distributive
=   (even y ∧ y > 0 ⇒ z′ = z×x^y) ∧ (even y ∧ y > 0 ⇒ Time)     definition of EvenPosP, definition of EvenPosT
=   EvenPosP ∧ EvenPosT
```

- Proved (`EvenPT refinement 1`, 5 steps, 5 checked by law):

```
    EvenPT ⇐ if y = 0 then ok else EvenPosPT fi                 EvenPT parts, EvenPosPT parts
=   EvenP ∧ EvenT ⇐ if y = 0 then ok else EvenPosP ∧ EvenPosT fi    idempotent
=   EvenP ∧ EvenT ⇐ if y = 0 then ok ∧ ok else EvenPosP ∧ EvenPosT fi    refinement by parts
⇐   (EvenP ⇐ if y = 0 then ok else EvenPosP fi) ∧ (EvenT ⇐ if y = 0 then ok else EvenPosT fi)    EvenP refinement 1, EvenT refinement 1
=   ⊤ ∧ ⊤                                                       identity
=   ⊤
```

- Proved (`OddPT refinement 1`, 5 steps, 5 checked by law):

```
    OddPT ⟸ z:= z×x. y:= y–1. EvenPT                            OddPT parts, EvenPT parts
=   OddP ∧ OddT ⟸ z:= z×x. y:= y–1. EvenP ∧ EvenT               assignment by parts
=   OddP ∧ OddT ⇐ (z:= z×x. y:= y–1. EvenP) ∧ (z:= z×x. y:= y–1. EvenT)    refinement by parts
⇐   (OddP ⟸ z:= z×x. y:= y–1. EvenP) ∧ (OddT ⟸ z:= z×x. y:= y–1. EvenT)    OddP refinement 1, OddT refinement 1
=   ⊤ ∧ ⊤                                                       identity
=   ⊤
```

- Proved (`PosPT parts`, 3 steps, 3 checked by law):

```
    PosPT                                           definition of PosPT
=   y > 0 ⇒ z′ = z×x^y ∧ Time                       distributive
=   (y > 0 ⇒ z′ = z×x^y) ∧ (y > 0 ⇒ Time)           definition of PosP, definition of PosT
=   PosP ∧ PosT
```

- Proved (`EvenPosPT refinement 1`, 5 steps, 5 checked by law):

```
    EvenPosPT ⟸ x:= x×x. y:= y div 2. t:= t+1. PosPT            EvenPosPT parts, PosPT parts
=   EvenPosP ∧ EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. PosP ∧ PosT    assignment by parts
=   EvenPosP ∧ EvenPosT ⇐ (x:= x×x. y:= y div 2. t:= t+1. PosP) ∧ (x:= x×x. y:= y div 2. t:= t+1. PosT)    refinement by parts
⇐   (EvenPosP ⟸ x:= x×x. y:= y div 2. t:= t+1. PosP) ∧ (EvenPosT ⟸ x:= x×x. y:= y div 2. t:= t+1. PosT)    EvenPosP refinement 1, EvenPosT refinement 1
=   ⊤ ∧ ⊤                                                       identity
=   ⊤
```

- Proved (`PosPT refinement 1`, 4 steps, 4 checked by law):

```
    PosPT ⇐ if even y then EvenPosPT else OddPT fi              PosPT parts, EvenPosPT parts, OddPT parts
=   PosP ∧ PosT ⇐ if even y then EvenPosP ∧ EvenPosT else OddP ∧ OddT fi    refinement by parts
⇐   (PosP ⇐ if even y then EvenPosP else OddP fi) ∧ (PosT ⇐ if even y then EvenPosT else OddT fi)    PosP refinement 1, PosT refinement 1
=   ⊤ ∧ ⊤                                                       identity
=   ⊤
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s34.aptop
x = 256, y = 0, z = 1024, t = 3
```

**Show:** the six refinements, one after the other. Each has the same form: name the two parts, share the assignments or the `if`, and use the two refinements from s28 and s33. The six `parts` calculations are short and can go by fast.

**Ampheck catches:** the bound depends on two facts about the log. It never decreases, and halving takes exactly one from it. The second is the law `log half`, and it needs `even y` and `y > 0`.

## Scene 8: Here it is in b4

Beats s35-s36, slides 87-87, 8:14 to 8:56.

Hehner ends with "here it is in C" (slide 87). We compile to b4 instead. Replace the program with the b4 code, then run it. Point at one refinement and its block: `OddPT` is `@z @x ml !z`, then `@y li $1 sb !y`, then a call of `_EvenPT`. `@x` fetches a variable, `!x` stores it, `li` puts a number on the stack, `ml` multiplies, `dv` divides, `md` is the remainder, `rt` returns.

### s35: Here it is in b4 (slides 87-87, 22 s)

The b4 code, in place of the program:

```
:0100
:_ZT
      li $1 !z
      _PT
      rt
:_PT
      @y li $2 md li $0 eq nt h0 07 jm >L1
      _EvenPT
      jm >L2
:L1
      _OddPT
:L2
      rt
:_EvenPT
      @y li $0 eq nt h0 07 jm >L3
      jm >L4
:L3
      _EvenPosPT
:L4
      rt
:_OddPT
      @z @x ml !z
      @y li $1 sb !y
      _EvenPT
      rt
:_EvenPosPT
      @x @x ml !x
      @y li $2 dv !y
      @t li $1 ad !t
      _PosPT
      rt
:_PosPT
      @y li $2 md li $0 eq nt h0 07 jm >L5
      _EvenPosPT
      jm >L6
:L5
      _OddPT
:L6
      rt
:main
      _ZT
      hl
:0201 :x
:0205 :y
:0209 :z
:020D :t
```

Nothing open.

Run:

```
$ interp --b4-code --x=2 --y=10 s34.aptop
# 242 bytes
```

### s36: Run it on the b4 machine (slides 87-87, 20 s)

The b4 code stays.

Nothing open.

Run:

```
$ interp --b4 --x=2 --y=10 s34.aptop
x = 256, y = 0, z = 1024, t = 3, time = 0
```

**Say this honestly:** the compiler is proved correct as long as each value fits in 32 bits and the stacks do not overflow. The reader of the program text, and the printer of the b4 code, are tested, not proved. The printer's text is assembled again by b4's own assembler, and must give the same bytes.

## Limits to state on screen or in the description

- **Proved by Ampheck, for rational `x` and `z` and natural `y` and `t`:** each refinement of the result (s02-s28) and of the time (s30-s33), and of both together (s34). Each step of each calculation is checked by a law. Lean then proves the same calculations again, with no automation.
- **Tested, not proved:** the script that writes the program from the refinements in Lean, and that finds the calculation for each refinement.
- **Only run:** every number in a `run`, and the time table and exact time in s29.
- The interpreter has exact rationals, and prints them as fractions: `x = 1.5` is `3/2`. On b4 a number that is not an integer is a rounded single-precision real.
- The slide's `y/2` is `y div 2` in the program, because on b4 `/` always gives a real. For even `y` they are equal.
- `log y` is rounded down in the program's comments and in the calculations, with `log 0 = 0`. Slide 56 has the real logarithm. For whole-number times the two bounds are the same, but this repo does not prove that.
- A correct refinement does not have to be executable or stop. The runs show that this program does, for the inputs shown.
- The b4 code is for whole numbers. With `x = 1.5` the compiler makes other code, with operations for reals.
- What Ampheck got for this video, and what it still cannot do, is in `ampheck-note.md`.
- What the interpreter cannot say yet is in `interpreter-gaps.md`.
- Fibonacci, slides 57-86, is not covered.
