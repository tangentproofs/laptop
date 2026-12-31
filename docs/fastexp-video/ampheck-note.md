# Fast exponentiation in Ampheck

**Yes, Ampheck checks the result refinements with rational bases.** Issue #59 asked if it could. At that time
(commit b4dcd8b) it could not write `z' = x^y`. It was extended for this video.

| File | What it proves | Calculations |
| --- | --- | --- |
| `Ampheck/Proofs/fastexp.calc` | each refinement of the result, `z' = x^y` | 19 |
| `Ampheck/Proofs/fastexp-time.calc` | each refinement of the time bound, `t' <= t + log y` | 13 |
| `Ampheck/Proofs/fastexp-both.calc` | each refinement of the two together, `P /\ Time`, from the other two files | 12 |

Each step is checked by a law. No condition is left open. `Ampheck/Proofs/FastExp.lean` proves the same
steps again in Lean, from the law twins and the rule tactics, with no automation.

    lake exe ampheck --check=Ampheck/Proofs/fastexp.calc
    lake build Ampheck.Proofs.FastExp

`ampheck/linear-time.calc` has the time of the slow program of slide 28, `t' = t + y`.

## What was added

- The operators `^`, `div`, `even`, `odd` and `log`. `log` is the binary logarithm rounded down, and
  `log 0 = 0`. These are now reserved words in a `.calc` file.
- `power.laws`: powers, squares and halves, parity, and the logarithm. `refinement.laws`: refinement by
  cases, and portation for `<=`. Each law has a proved twin in Lean.
- Refinement by parts, for s34. `refinement.laws` has it for `/\` and for `if`. For assignments it is a rule,
  `assignment by parts`: `z:= e. A /\ B` equals `(z:= e. A) /\ (z:= e. B)`. It is false for a program in the place of
  `z:= e`, and Ampheck refuses that.
- A file can extend two files, if they have the same state and no name has two meanings.
- A law can have a condition, such as `even y`. Ampheck must find it in the context, or it refuses the step.
- Mixed rational and natural state: the three calculations use `state x: rat`, `state z: rat`,
  `state y: nat` and `state t: nat`. Rational arithmetic uses `/` for division by a numeral;
  `div` remains the whole-number quotient. The Lean translation uses `Rat` for the base and
  accumulator, with rational twins of the power laws. All FastExp calculations enforce zero
  automation during their Lean build.
- A domain that Ampheck does not know is refused.

## What Ampheck still cannot do

- **The exact time**, `t' = t + log y`. Nobody proved it here. It was only run, for `y` up to 999.
