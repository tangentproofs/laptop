import Ampheck.Twins

/-! Rational arithmetic certificates and their generated Lean proofs. -/
set_option ampheck.requireNoAutomation true

namespace Ampheck.Proofs.Rational
ampheck_proofs "rational.calc"
end Ampheck.Proofs.Rational

example (a b : Rat) (h : 0 ≤ b) : a ≤ a + b := by law "upper bound"
