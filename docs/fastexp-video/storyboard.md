# Storyboard: fast exponentiation, step by step

Source: Hehner, FMSD lecture 12, slides 1-56. Data: `hehner-fast-exp.steps.json`.

Length: 480 seconds (8.0 minutes), 34 beats in 7 scenes. The narration for each beat is in the JSON.

The video is about the program and Hehner's method. It shows no Lean. Lean is the checker underneath.

## Layout

- **Left:** the program (`code`), as the aPToP interpreter reads it. The new line is bright. Each `--` line says which specification a name stands for.
- **Right, top:** "To refine" (`holes`) and "To prove" (`goals`), in Hehner's notation (`text`).
- **Right, bottom:** the interpreter run (`run`), like a terminal.
- An item keeps its id until it closes. So it can fade in, change in place, and fade out (`diff`).
- When both lists are empty, show "Nothing open". This occurs first at s10.
- A line with `NOT REFINED YET` is not part of the solution. The power operator stands in for a specification that has no refinement yet, so that the step can run. Give it another colour.

The blocks below are copied from the JSON, with the first run of each step. `scripts/test_fastexp_steps.py` checks that they agree.

## Scene 1: The problem

Beats s01-s04, slides 1-8, 0:00 to 0:59.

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
z′ = x^y
⇐ z:= 1. z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s02.aptop
x = 2, y = 10, z = 1024
```

### s03: Proof: the substitution law (slides 5-6, 10 s)

The program does not change.

- To refine (`refineP`):

```
z′ = z×x^y
```

- To prove (`refineZ.proof`):

```
  z′ = 1×x^y
⇒ z′ = x^y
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

Run:

```
$ interp --x=2 --y=10 s04.aptop
x = 2, y = 10, z = 1024
```

## Scene 2: The simple program

Beats s05-s10, slides 9-28, 0:59 to 2:29.

On the slides, the proof lines appear and then disappear. Here they are obligations that open, change and close. At s08 the last stand-in goes away: from then on `y` ends at 0, because the program does the work. End with nothing open: correct, but slow.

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
  y=0
∧ ok
⇒ z′ = z×x^y
```

- To prove (`refineP.proof.positive`):

```
  y⧧0
∧ (y>0 ⇒ z′ = z×x^y)
⇒ z′ = z×x^y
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
  y=0
∧ ok
∧ z′ = z
⇒ z = z×x^0
```

- To prove (`refineP.proof.positive`):

```
  y⧧0
∧ (y>0 ⇒ z′ = z×x^y)
⇒ z′ = z×x^y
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
y>0 ⇒ z′ = z×x^y
⇐ z:= z×x. y:= y-1. z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s08.aptop
x = 2, y = 0, z = 1024
```

### s09: Proof: substitute twice (slides 23-25, 12 s)

The program does not change.

- To prove (`refinePosP.proof`):

```
  z′ = z×x×x^(y-1)
∧ y>0
⇒ z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s09.aptop
x = 2, y = 0, z = 1024
```

### s10: Correct, but slow (slides 26-28, 16 s)

The program does not change.

Nothing open.

Run:

```
$ interp --x=2 --y=10 s10.aptop
x = 2, y = 0, z = 1024
```

**The checker catches:** (1) Hehner says that the else part is "so direct I won't write it". The checker needs the fact that a natural number that is not zero is positive. (2) "Law of Exponents" on slide 26 needs `y>0`, because `y-1` must be natural.

## Scene 3: Cut y in half

Beats s11-s17, slides 29-37, 2:29 to 3:52.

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
  even y
∧ (even y ∧ y>0 ⇒ z′ = z×x^y)
∧ y>0
⇒ z′ = z×x^y
```

- To prove (`refinePosP'.proof.odd`):

```
  ¬even y
∧ (odd y ⇒ z′ = z×x^y)
∧ y>0
⇒ z′ = z×x^y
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
even y ∧ y>0 ⇒ z′ = z×x^y
⇐ x:= x×x. y:= y/2. z′ = z×x^y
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
  z′ = z×(x×x)^(y/2)
∧ even y
∧ y>0
⇒ z′ = z×x^y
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
  z′ = z×x×x^(y-1)
∧ odd y
⇒ z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s16.aptop
x = 256, y = 0, z = 1024
```

### s17: Correct again, and faster (slides 37-37, 11 s)

The program does not change.

Nothing open.

Run:

```
$ interp --x=2 --y=10 s17.aptop
x = 256, y = 0, z = 1024
```

**The checker catches:** slide 34 gives "Law of Exponents" as the reason for `(x×x)^(y/2) = x^y`. This needs `even y`: for `y=3` the checker's natural-number halving makes the left side `x^2`. Highlight `even y` in s14.

## Scene 4: Do not throw information away

Beats s18-s23, slides 38-43, 3:52 to 5:10.

Two times, Hehner makes the called specification stronger in words. Each time an obligation opens for the reason that he says aloud. This is the best scene for the obligations panel, so give it space.

### s18: Keep what we know: y is positive (slides 38-39, 21 s)

New in the program:

```
EvenPosP ⇐ x:= x×x. y:= y div 2. PosP
```

- To prove (`refineEvenPosP'.proof.half`):

```
  (y/2>0 ⇒ z′ = z×(x×x)^(y/2))
∧ even y
∧ y>0
⇒ y/2>0
```

- To prove (`refineEvenPosP'.proof.product`):

```
  even y
∧ y>0
∧ y/2>0
∧ z′ = z×(x×x)^(y/2)
⇒ z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s18.aptop
x = 256, y = 0, z = 1024
```

### s19: Half of an even positive number (slides 39-39, 11 s)

The program does not change.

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

- To prove (`refineOddP'.proof.parity`):

```
  (even (y-1) ⇒ z′ = z×x×x^(y-1))
∧ odd y
⇒ even (y-1)
```

- To prove (`refineOddP'.proof.product`):

```
  odd y
∧ even (y-1)
∧ z′ = z×x×x^(y-1)
⇒ z′ = z×x^y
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
  y=0
∧ ok
∧ even y
⇒ z′ = z×x^y
```

- To prove (`refineEvenP.proof.positive`):

```
  y⧧0
∧ (even y ∧ y>0 ⇒ z′ = z×x^y)
∧ even y
⇒ z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s22.aptop
x = 256, y = 0, z = 1024
```

### s23: Nothing open (slides 43-43, 7 s)

The program does not change.

Nothing open.

Run:

```
$ interp --x=2 --y=10 s23.aptop
x = 256, y = 0, z = 1024
```

**The checker catches:** the two spoken arguments, "half of it is at least 1" and "subtract 1 and it is even", become the obligations `y/2>0` and `even (y-1)`. Also, when Hehner asks "have we already - no", the panel shows the answer: one specification is still to refine.

## Scene 5: A better first test, and the flow charts

Beats s24-s26, slides 44-50, 5:10 to 5:54.

Replace the first test. Then show the flow charts of slides 46-50 as they change, with nothing open.

### s24: A better first test (slides 44-45, 14 s)

New in the program:

```
P ⇐ if even y then EvenP else OddP fi
```

- To prove (`refineP'.proof.even`):

```
  even y
∧ (even y ⇒ z′ = z×x^y)
⇒ z′ = z×x^y
```

- To prove (`refineP'.proof.odd`):

```
  ¬even y
∧ (odd y ⇒ z′ = z×x^y)
⇒ z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s24.aptop
x = 256, y = 0, z = 1024
```

### s25: The fast program (slides 45-45, 8 s)

The program does not change.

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

**The checker does not catch:** why this test is better. That is an argument about probability, and nothing here proves it.

## Scene 6: Add time

Beats s27-s29, slides 51-55, 5:54 to 6:43.

Insert `t:= t+1` in the program. The old proof opens again and closes at once, and `t` appears in the run. Then run the program for `y` from 0 to 999 and show the table.

### s27: Add the time variable (slides 51-51, 16 s)

New in the program:

```
EvenPosP ⇐ x:= x×x. y:= y div 2. t:= t+1. PosP
```

- To prove (`refineEvenPosP''.proof`):

```
even y ∧ y>0 ⇒ z′ = z×x^y
⇐ x:= x×x. y:= y/2. t:= t+1. y>0 ⇒ z′ = z×x^y
```

Run:

```
$ interp --x=2 --y=10 s27.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s28: The result does not depend on time (slides 51-51, 8 s)

The program does not change.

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
  agrees:= agrees ∧ (n=0 ∨ 2^t≤n ∧ n<2^(t+1))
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

Beats s30-s34, slides 56-56, 6:43 to 8:00.

Hehner leaves these proofs to the viewer. Open six obligations, close four, and stop on the two that matter. Then join the result and the time. End on the whole program, its run, and nothing open.

### s30: Bound the time by log y (slides 56-56, 17 s)

New in the program:

```
Start ⇐ z:= 1. T
T ⇐ if even y then EvenT else OddT fi
EvenT ⇐ if y=0 then ok else EvenPosT fi
OddT ⇐ z:= z×x. y:= y-1. EvenT
EvenPosT ⇐ x:= x×x. y:= y div 2. t:= t+1. PosT
PosT ⇐ if even y then EvenPosT else OddT fi
```

- To prove (`timeZ.proof`):

```
T
⇐ z:= 1. T
```

- To prove (`timeP.proof`):

```
T
⇐ if even y then even y ⇒ T else odd y ⇒ T fi
```

- To prove (`timeEven.proof`):

```
even y ⇒ T
⇐ if y=0 then ok else even y ∧ y>0 ⇒ T fi
```

- To prove (`timeOdd.proof`):

```
odd y ⇒ T
⇐ z:= z×x. y:= y-1. even y ⇒ T
```

- To prove (`timeEvenPos.proof`):

```
even y ∧ y>0 ⇒ T
⇐ x:= x×x. y:= y/2. t:= t+1. y>0 ⇒ T
```

- To prove (`timePos.proof`):

```
y>0 ⇒ T
⇐ if even y then even y ∧ y>0 ⇒ T else odd y ⇒ T fi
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
odd y ⇒ T
⇐ z:= z×x. y:= y-1. even y ⇒ T
```

- To prove (`timeEvenPos.proof`):

```
even y ∧ y>0 ⇒ T
⇐ x:= x×x. y:= y/2. t:= t+1. y>0 ⇒ T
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
  odd y
∧ y-1⧧0
∧ t′ ≤ t+floor (log (y-1))
⇒ t′ ≤ t+floor (log y)
```

- To prove (`timeEvenPos.proof`):

```
  even y
∧ y>0
∧ y≥2
∧ y/2>0
∧ t′ ≤ t+1+floor (log (y/2))
⇒ t′ ≤ t+floor (log y)
```

Run:

```
$ interp --x=2 --y=10 s32.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s33: The time bound is proved (slides 56-56, 11 s)

The program does not change.

Nothing open.

Run:

```
$ interp --x=2 --y=10 s33.aptop
x = 256, y = 0, z = 1024, t = 3
```

### s34: Result and time together (slides 56-56, 19 s)

New in the program:

```
Start ⇐ z:= 1. PT
PT ⇐ if even y then EvenPT else OddPT fi
EvenPT ⇐ if y=0 then ok else EvenPosPT fi
OddPT ⇐ z:= z×x. y:= y-1. EvenPT
EvenPosPT ⇐ x:= x×x. y:= y div 2. t:= t+1. PosPT
PosPT ⇐ if even y then EvenPosPT else OddPT fi
```

Nothing open.

Run:

```
$ interp --x=2 --y=10 s34.aptop
x = 256, y = 0, z = 1024, t = 3
```

**The checker catches:** the bound depends on two facts about the log. It never decreases, and halving takes exactly one from it. The second needs `y≥2`, which comes from `even y` and `y>0`.

## Limits to state on screen or in the description

- **Proved** (Lean checks it): each refinement of each step, when its obligations are closed. This includes the bound `t′ ≤ t + log y` in s30-s34. The programs on the screen are translated by a script from the refinements that Lean checks. The script itself is tested, not proved.
- **Only run:** every number in a `run`, and the time table and exact time in s29.
- The specifications are about rational `x` and `z`. The interpreter has integers and single-precision reals. The runs with 1.5 are exact, but in general a real run is rounded.
- The slide's `y/2` is `y div 2` in the program, because `/` always gives a real in the interpreter. For even `y` they are equal.
- The obligations write `floor (log y)`, because that is what Lean checks. Slide 56 writes `log y`. For whole-number times the two bounds are the same, but this repo does not prove that.
- A correct refinement does not have to be executable or stop. The runs show that this program does, for the inputs shown.
- Ampheck did not check this example. See `ampheck-note.md`.
- What the interpreter cannot say yet is in `interpreter-gaps.md`.
- Fibonacci, slides 57-87, is not covered.
