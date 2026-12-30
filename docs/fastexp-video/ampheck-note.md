# Fast exponentiation in Ampheck

**Yes, Ampheck checks this example, for whole numbers.** Issue #59 asked if it could. At that time
(commit b4dcd8b) it could not write `z' = x^y`. It was extended for this video.

| File | What it proves | Calculations |
| --- | --- | --- |
| `Ampheck/Proofs/fastexp.calc` | each refinement of the result, `z' = x^y` | 19 |
| `Ampheck/Proofs/fastexp-time.calc` | each refinement of the time bound, `t' <= t + log y` | 13 |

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
- A law can have a condition, such as `even y`. Ampheck must find it in the context, or it refuses the step.
- A domain that Ampheck does not know is refused. Before, `state x: rat` was accepted and then meant `int`.

## What Ampheck still cannot do

- **Rational numbers.** Hehner's `x` and `z` are rational. Here they are integers. Lean has a separate
  proof of each refinement for rational numbers, in `Aptop/Examples/FastExp`.
  [Issue #80](https://github.com/tangentproofs/laptop/issues/80).
- **The join of result and time** (s34). Lean proves it. Ampheck has a calculation for each part, but not for
  `P /\ Time`. [Issue #81](https://github.com/tangentproofs/laptop/issues/81).
- **The exact time**, `t' = t + log y`. Nobody proved it here. It was only run, for `y` up to 999.
