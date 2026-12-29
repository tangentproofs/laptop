# Can Ampheck check this example?

**No, not today.** Ampheck (called Netty in issue #59) cannot write the
specification `z' = x^y`, so it cannot check any step of the result part. Use
Lean for this video. What follows was tested on 2026-12-29 at commit b4dcd8b.

## What Ampheck can do now

The issue says less than is true today. Ampheck has assignment, sequential
composition, `ok`, `if`, named specifications, `refine`, the substitution law and
polynomial arithmetic. It can check a loop, and Lean proves each step again.

As a test, `ampheck/linear-time.calc` proves the time of the slow program from
slide 28: `t' = t + y`, with one tick for each turn. Result: 16 steps, all
checked by Ampheck. In Lean, 9 steps came from the laws, 7 from the rule tactics,
and 0 from automation. When I changed one line to a wrong one, Ampheck refused it.

    lake exe ampheck --check=docs/fastexp-video/ampheck/linear-time.calc

## What stops it here

| Needed | Tried | Ampheck says |
| --- | --- | --- |
| powers | `z' = x^y` | unexpected character `^` |
| division | `y:= y/2. P` | unexpected character `/` |
| even, odd | `even y => P` | unexpected `y` after the expression |
| logarithm | `t' <= t + log y` | unexpected `y` after the expression |
| rationals | `state x, z: rat` | accepted, but see below |

**Be careful with `rat`.** Ampheck accepts `state x, z: rat` with no warning. The
Lean theorem it makes then has `x z : Int`. So a proof "about rationals" is only a
proof about integers. It should refuse a domain that it does not know.

## What must be added

For the result part:

1. Powers: the operator, its parser level, and the laws `x^0 = 1`,
   `x^(y+1) = x*x^y` and `x^(2*y) = (x*x)^y`. Arithmetic now works on
   polynomials with fixed exponents, so `x^y` must be opaque to it or handled
   by these laws.
2. `even` and `odd`. Function application does not exist. `even y` can be written
   as `exists k: nat. y = 2*k`, which does parse, but each step then needs
   quantifier laws.
3. Halving. `/` needs a rule for when the result is natural, as `y-1` has now.
4. A real `rat` domain, in the kernel and in the Lean translation.

For the time part, also:

5. `log`, with `log (y/2) + 1 = log y` for even `y > 0`, and monotonicity.
6. Reasoning with inequalities. Now `arithmetic` accepts two comparisons only
   when they have the same normal form. It cannot conclude `a <= c` from
   `a <= b` and `b <= c`. A law file can state transitivity, and then each use
   is a step by hand.

## Is the time analysis in reach?

- Linear time, such as the slow program: yes, it works now.
- The bound `t' <= t + log y`: no. It needs items 2, 3, 5 and 6.

The result part is closer than the log bound, but both are real work on the
kernel, its laws and the Lean translation. They are not only new law files.

## Should you trust it?

- Trust a calculation when `ampheck_proofs` also makes its Lean theorem, and you
  have read the statement of that theorem. Lean then does the checking.
- Do not trust `--check` alone for a domain other than `int`, `nat` or `bin`.
- Do not say in the video that Ampheck checked fast exponentiation. It did not.
