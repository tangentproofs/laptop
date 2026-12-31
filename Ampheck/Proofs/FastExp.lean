import Ampheck.Twins

/-!
# Fast exponentiation, as calculations

Hehner's fast exponentiation (aPToP lecture 12), refinement by refinement, as the
video of `docs/fastexp-video/` shows it: `fastexp.calc` is the result part and
`fastexp-time.calc` the bound `t′ ≤ t + log y`. `fastexp-both.calc` joins them by
Refinement by Parts: it uses the 12 refinements of the other two. The kernel checks each step by the
law it names, and Lean proves it again from the law's twin.

The theorems are about `x z : Rat` and `y t : Int` with `0 ≤ y` and `0 ≤ t`.
-/

set_option ampheck.requireNoAutomation true

namespace Ampheck.Proofs.FastExp
ampheck_proofs "fastexp.calc"
end Ampheck.Proofs.FastExp

namespace Ampheck.Proofs.FastExpTime
ampheck_proofs "fastexp-time.calc"
end Ampheck.Proofs.FastExpTime

namespace Ampheck.Proofs.FastExpBoth
-- The specifications and the refinements of the two files that it extends.
open FastExp FastExpTime
ampheck_proofs "fastexp-both.calc"
end Ampheck.Proofs.FastExpBoth
