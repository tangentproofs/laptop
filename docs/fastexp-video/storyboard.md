# Storyboard: fast exponentiation, step by step

Source: Hehner, FMSD lecture 12, slides 1-56. Data: `hehner-fast-exp.steps.json`.

Length: 461 seconds (7.7 minutes), 34 beats in 7 scenes. The narration for each beat is in the JSON.

## Layout

- **Left:** Hehner's refinements, as on the slides. The current one is bright.
- **Right, top:** "To refine" (`holes`): specifications with no body yet.
- **Right, bottom:** "To prove" (`goals`): the exact Lean goals.
- An item keeps its id until it closes. So it can fade in, change in place, and fade out (`diff`).
- When both lists are empty, show "Nothing open". This occurs first at s10.

The goal blocks below are copied from the JSON. `scripts/test_fastexp_steps.py` checks that they agree.

## Scene 1: The problem

Beats s01-s04, slides 1-8, 0:00 to 0:49.

Introduce the two panels. Left: Hehner's lines. Right: Lean, with "to refine" above "to prove". The first open item is the problem itself. When the body is written, it closes and two new items open.

### s01: The problem (slides 1-2, 15 s)

Left: `z' = x^y`, no refinement yet

Right:

```lean
-- to refine
⊢ Refinement Z
```

### s02: Start the accumulator at 1 (slides 3-4, 15 s)

Left: `z' = x^y` is refined by `z:= 1. z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement P
-- to prove
⊢ Z ⇐ (assignZ fun x => 1) ;; P
```

### s03: Proof: the substitution law (slides 5-6, 10 s)

Left: `z' = x^y` is refined by `z:= 1. z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement P
-- to prove
s s' : ES
h : s'.z = 1 * s.x ^ s.y
⊢ s'.z = s.x ^ s.y
```

### s04: One is the identity for times (slides 7-8, 9 s)

Left: `z' = x^y` is refined by `z:= 1. z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement P
```

## Scene 2: The simple program

Beats s05-s10, slides 9-28, 0:49 to 2:14.

On the slides, the proof lines appear and then disappear. Here they are goals that open, change and close. End with an empty panel: correct, but slow.

### s05: Refine P: test for zero (slides 9-12, 15 s)

Left: `z' = z*x^y` is refined by `if y=0 then ok else y>0 => z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement PosP
-- to prove
case inl
s s' : ES
hy : s.y = 0
h : ok s s'
⊢ P s s'

case inr
s s' : ES
hy : ¬s.y = 0
h : PosP s s'
⊢ P s s'
```

### s06: Proof of the zero case (slides 13-16, 13 s)

Left: `z' = z*x^y` is refined by `if y=0 then ok else y>0 => z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement PosP
-- to prove
case inl
s s' : ES
hy : s.y = 0
h : ok s s'
hz : s'.z = s.z
⊢ s.z = s.z * s.x ^ 0

case inr
s s' : ES
hy : ¬s.y = 0
h : PosP s s'
⊢ P s s'
```

### s07: Both cases close (slides 17-18, 14 s)

Left: `z' = z*x^y` is refined by `if y=0 then ok else y>0 => z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement PosP
```

### s08: Multiply in one factor (slides 19-22, 16 s)

Left: `y>0 => z' = z*x^y` is refined by `z:= z*x. y:= y-1. z' = z*x^y`

Right:

```lean
-- to prove
⊢ PosP ⇐ (assignZ fun s => s.z * s.x) ;; (assignY fun s => s.y - 1) ;; P
```

### s09: Proof: substitute twice (slides 23-25, 12 s)

Left: `y>0 => z' = z*x^y` is refined by `z:= z*x. y:= y-1. z' = z*x^y`

Right:

```lean
-- to prove
s s' : ES
h : s'.z = s.z * s.x * s.x ^ (s.y - 1)
hy : 0 < s.y
⊢ s'.z = s.z * s.x ^ s.y
```

### s10: Correct, but slow (slides 26-28, 15 s)

Left: `y>0 => z' = z*x^y` is refined by `z:= z*x. y:= y-1. z' = z*x^y`

Right: nothing open.

**The machine catches:** (1) Hehner says that the else part is "so direct I won't write it". Lean needs the fact that a natural number that is not zero is positive. (2) "Law of Exponents" on slide 26 is true only for `y > 0`. In Lean, `0 - 1 = 0` for naturals, so the hypothesis is really used.

## Scene 3: Cut y in half

Beats s11-s17, slides 29-37, 2:14 to 3:36.

Strike out the old refinement of the positive case and write the split below it. The specification does not move. Show that both panels were empty, and that this one change opens four items.

### s11: Split into even and odd (slide 29, 15 s)

Left: `y>0 => z' = z*x^y` is refined by `if even y then even y and y>0 => z' = z*x^y else odd y => z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement EvenPosP
⊢ Refinement OddP
-- to prove
case inl
s s' : ES
he : Even s.y
h : EvenPosP s s'
hy : 0 < s.y
⊢ P s s'

case inr
s s' : ES
he : ¬Even s.y
h : OddP s s'
hy : 0 < s.y
⊢ P s s'
```

### s12: The split is correct (slide 29, 10 s)

Left: `y>0 => z' = z*x^y` is refined by `if even y then even y and y>0 => z' = z*x^y else odd y => z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement EvenPosP
⊢ Refinement OddP
```

### s13: Even: square x, halve y (slide 30, 10 s)

Left: `even y and y>0 => z' = z*x^y` is refined by `x:= x*x. y:= y/2. z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement OddP
-- to prove
⊢ EvenPosP ⇐ (assignX fun s => s.x * s.x) ;; (assignY fun s => s.y / 2) ;; P
```

### s14: Proof: substitute twice (slides 31-33, 13 s)

Left: `even y and y>0 => z' = z*x^y` is refined by `x:= x*x. y:= y/2. z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement OddP
-- to prove
s s' : ES
h : s'.z = s.z * (s.x * s.x) ^ (s.y / 2)
he : Even s.y
hy : 0 < s.y
⊢ s'.z = s.z * s.x ^ s.y
```

### s15: The even case closes (slides 34-35, 14 s)

Left: `even y and y>0 => z' = z*x^y` is refined by `x:= x*x. y:= y/2. z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement OddP
```

### s16: Odd: the same as before (slides 36-37, 9 s)

Left: `odd y => z' = z*x^y` is refined by `z:= z*x. y:= y-1. z' = z*x^y`

Right:

```lean
-- to prove
s s' : ES
h : s'.z = s.z * s.x * s.x ^ (s.y - 1)
ho : Odd s.y
⊢ s'.z = s.z * s.x ^ s.y
```

### s17: Correct again, and faster (slide 37, 11 s)

Left: `odd y => z' = z*x^y` is refined by `z:= z*x. y:= y-1. z' = z*x^y`

Right: nothing open.

**The machine catches:** slide 34 gives "Law of Exponents" as the reason for `(x*x)^(y/2) = x^y`. This needs `even y`: for `y = 3` the left side is `x^2`. Highlight `he : Even s.y` in s14.

## Scene 4: Do not throw information away

Beats s18-s23, slides 38-43, 3:36 to 4:54.

Two times, Hehner makes the called specification stronger in words. Each time Lean opens a goal for the reason that he says aloud. This is the best scene for the goals panel, so give it space.

### s18: Keep what we know: y is positive (slides 38-39, 21 s)

Left: `even y and y>0 => z' = z*x^y` is refined by `x:= x*x. y:= y/2. y>0 => z' = z*x^y`

Right:

```lean
-- to prove
s s' : ES
h : PosP { x := s.x * s.x, z := s.z, y := s.y / 2, t := s.t } s'
he : Even s.y
hy : 0 < s.y
⊢ 0 < s.y / 2

s s' : ES
he : Even s.y
hy : 0 < s.y
hhalf : 0 < s.y / 2
h : s'.z = s.z * (s.x * s.x) ^ (s.y / 2)
⊢ s'.z = s.z * s.x ^ s.y
```

### s19: Half of an even positive number (slide 39, 11 s)

Left: `even y and y>0 => z' = z*x^y` is refined by `x:= x*x. y:= y/2. y>0 => z' = z*x^y`

Right: nothing open.

### s20: Keep what we know: y becomes even (slide 40, 17 s)

Left: `odd y => z' = z*x^y` is refined by `z:= z*x. y:= y-1. even y => z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement EvenP
-- to prove
s s' : ES
h : EvenP { x := s.x, z := s.z * s.x, y := s.y - 1, t := s.t } s'
ho : Odd s.y
⊢ Even (s.y - 1)

s s' : ES
ho : Odd s.y
heven : Even (s.y - 1)
h : s'.z = s.z * s.x * s.x ^ (s.y - 1)
⊢ s'.z = s.z * s.x ^ s.y
```

### s21: One problem not solved yet (slide 41, 10 s)

Left: `odd y => z' = z*x^y` is refined by `z:= z*x. y:= y-1. even y => z' = z*x^y`

Right:

```lean
-- to refine
⊢ Refinement EvenP
```

### s22: Even: test for zero (slides 42-43, 12 s)

Left: `even y => z' = z*x^y` is refined by `if y=0 then ok else even y and y>0 => z' = z*x^y`

Right:

```lean
-- to prove
case inl
s s' : ES
hy : s.y = 0
h : ok s s'
he : Even s.y
⊢ P s s'

case inr
s s' : ES
hy : ¬s.y = 0
h : EvenPosP s s'
he : Even s.y
⊢ P s s'
```

### s23: Nothing open (slide 43, 7 s)

Left: `even y => z' = z*x^y` is refined by `if y=0 then ok else even y and y>0 => z' = z*x^y`

Right: nothing open.

**The machine catches:** the two spoken arguments, "half of it is at least 1" and "subtract 1 and it is even", become the goals `0 < s.y / 2` and `Even (s.y - 1)`. Also, when Hehner asks "have we already - no", the panel shows the answer: one specification is still to refine.

## Scene 5: A better first test, and the flow charts

Beats s24-s26, slides 44-50, 4:54 to 5:37.

Replace the first test. Then show the flow charts of slides 46-50 as they change, with an empty goals panel. The text of s26 is all six refinements in one theorem.

### s24: A better first test (slides 44-45, 14 s)

Left: `z' = z*x^y` is refined by `if even y then even y => z' = z*x^y else odd y => z' = z*x^y`

Right:

```lean
-- to prove
case inl
s s' : ES
he : Even s.y
h : EvenP s s'
⊢ P s s'

case inr
s s' : ES
he : ¬Even s.y
h : OddP s s'
⊢ P s s'
```

### s25: The fast program (slide 45, 8 s)

Left: `z' = z*x^y` is refined by `if even y then even y => z' = z*x^y else odd y => z' = z*x^y`

Right: nothing open.

### s26: Loops turned inside out (slides 46-50, 21 s)

Left: `z' = x^y` is refined by `the whole program`

Right: nothing open.

**The machine does not catch:** why this test is better. That is an argument about probability, and nothing here proves it.

## Scene 6: Add time

Beats s27-s29, slides 51-55, 5:37 to 6:24.

Insert `t:= t+1` in the left panel. The old proof opens again and closes at once. Then show the table, computed by Lean.

### s27: Add the time variable (slide 51, 14 s)

Left: `even y and y>0 => z' = z*x^y` is refined by `x:= x*x. y:= y/2. t:= t+1. y>0 => z' = z*x^y`

Right:

```lean
-- to prove
⊢ EvenPosP ⇐ (assignX fun s => s.x * s.x) ;; (assignY fun s => s.y / 2) ;; tick ;; PosP
```

### s28: The result does not depend on time (slide 51, 8 s)

Left: `even y and y>0 => z' = z*x^y` is refined by `x:= x*x. y:= y/2. t:= t+1. y>0 => z' = z*x^y`

Right: nothing open.

### s29: Measure the time (slides 52-55, 25 s)

Left: `time` is refined by `if y=0 then t' = t else t' = t + floor (log y)`

Right: nothing open.

**Say this honestly:** the table and the exact time are tested (y up to 999), not proved. The function that counts the ticks was written by hand from the program. No proof connects it to the refinements. "P is refined by P" is also a correct refinement and it never stops, so time is what excludes that program.

## Scene 7: Prove the time bound

Beats s30-s34, slides 56-56, 6:24 to 7:41.

Hehner leaves these proofs to the viewer. Open six goals, close four, and stop on the two that matter. Then join the result and the time. End on the final file with an empty panel.

### s30: Bound the time by log y (slide 56, 17 s)

Left: `T = if y=0 then t' = t else t' <= t + log y` is refined by `the same six refinements`

Right:

```lean
-- to prove
⊢ T ⇐ (assignZ fun x => 1) ;; T

⊢ T ⇐ Spec.cond (fun s => Even s.y) EvenT OddT

⊢ EvenT ⇐ Spec.cond (fun s => s.y = 0) ok EvenPosT

⊢ OddT ⇐ (assignZ fun s => s.z * s.x) ;; (assignY fun s => s.y - 1) ;; EvenT

⊢ EvenPosT ⇐ (assignX fun s => s.x * s.x) ;; (assignY fun s => s.y / 2) ;; tick ;; PosT

⊢ PosT ⇐ Spec.cond (fun s => Even s.y) EvenPosT OddT
```

### s31: Four are easy (slide 56, 9 s)

Left: `T = if y=0 then t' = t else t' <= t + log y` is refined by `the same six refinements`

Right:

```lean
-- to prove
⊢ OddT ⇐ (assignZ fun s => s.z * s.x) ;; (assignY fun s => s.y - 1) ;; EvenT

⊢ EvenPosT ⇐ (assignX fun s => s.x * s.x) ;; (assignY fun s => s.y / 2) ;; tick ;; PosT
```

### s32: What the timing depends on (slide 56, 21 s)

Left: `even y and y>0 => T` is refined by `x:= x*x. y:= y/2. t:= t+1. y>0 => T`

Right:

```lean
-- to prove
case neg
s s' : ES
ho : Odd s.y
h1 : ¬s.y - 1 = 0
h : s'.t ≤ s.t + ↑(Nat.log 2 (s.y - 1))
⊢ s'.t ≤ s.t + ↑(Nat.log 2 s.y)

s s' : ES
he : Even s.y
hy : 0 < s.y
h2 : 2 ≤ s.y
hhalf : 0 < s.y / 2
h : s'.t ≤ s.t + 1 + ↑(Nat.log 2 (s.y / 2))
⊢ s'.t ≤ s.t + ↑(Nat.log 2 s.y)
```

### s33: The time bound is proved (slide 56, 11 s)

Left: `even y and y>0 => T` is refined by `x:= x*x. y:= y/2. t:= t+1. y>0 => T`

Right: nothing open.

### s34: Result and time together (slide 56, 19 s)

Left: `z' = x^y and T` is refined by `the whole program with t:= t+1`

Right: nothing open.

**The machine catches:** the bound depends on two facts about the log. It never decreases, and halving takes exactly one from it. The second needs `y >= 2`, which comes from `even y` and `y > 0`.

## Limits to state on screen or in the description

- The proofs show that each refinement is correct. `Refinement S` does not show that a body is executable. A reader can see that the final bodies use only assignment, `if`, `ok` and calls.
- Slide 56 writes `log y` with no floor. The Lean `T` uses `Nat.log 2 y`, the floor. For finite whole-number times the two bounds are the same, but this repo does not prove that.
- The time table in s29 is a test of a hand-written tick counter. Only the bound `T` in s30-s34 is proved.
- Slide 51 adds `t:= t+1` to one refinement. In s30-s34 the whole program is checked with it.
- Ampheck did not check this example. See `ampheck-note.md`.
- Fibonacci, slides 57-87, is not covered.
