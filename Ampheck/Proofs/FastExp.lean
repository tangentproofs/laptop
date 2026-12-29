import Ampheck.Twins

/-!
# Fast exponentiation, as calculations

Hehner's fast exponentiation (aPToP lecture 12), refinement by refinement, as the
video of `docs/fastexp-video/` shows it: `fastexp.calc` is the result part and
`fastexp-time.calc` the bound `t′ ≤ t + log y`. The kernel checks each step by the
law it names, and Lean proves it again from the law's twin.

The Lean theorems are about `x z : Int` and `y t : Int` with `0 ≤ y` and `0 ≤ t`.
Hehner's `x` and `z` are rational, which Ampheck cannot say yet.
-/

namespace Ampheck.Proofs.FastExp
ampheck_proofs "fastexp.calc"
end Ampheck.Proofs.FastExp

namespace Ampheck.Proofs.FastExpTime
ampheck_proofs "fastexp-time.calc"
end Ampheck.Proofs.FastExpTime
