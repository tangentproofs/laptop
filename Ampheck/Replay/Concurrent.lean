import Ampheck.Lean
import Ampheck.Twins

/-!
# Tests: concurrent composition, proved again in Lean

`concurrent.calc` has the examples of Section 8.0 and one theorem for each form that
`P || Q` can take. The command below fails if a step cannot be proved. The examples
after it write out in Lean what some of the theorems must say, so that a wrong
translation of `||` cannot prove a wrong theorem unseen.
-/

namespace Ampheck.Proofs.Concurrent

ampheck_proofs "../Proofs/concurrent.calc"

/-- The right process reads the value that `x` had at the start. -/
example (x y n x' y' n' : Int) (h : 0 ≤ n) (h' : 0 ≤ n') :
    (((∃ x₁ : Int, x₁ = x + 1 ∧ x' = x₁ - 1) ∧ y' = x ∧ n' = n)) = (x' = x ∧ y' = x ∧ n' = n) :=
  by simpa only [and_assoc] using local_steps x y n h x' y' n' h'

/-- In `P || Q. R || S` the second stage reads what the first one wrote. -/
example (x y n x' y' n' : Int) (h : 0 ≤ n) (h' : 0 ≤ n') :
    (∃ x₁ y₁ n₁ : Int, 0 ≤ n₁ ∧ (x₁ = y ∧ y₁ = x ∧ n₁ = n) ∧ (x' = y₁ ∧ y' = x₁ ∧ n' = n₁)) =
      (x' = x ∧ y' = y ∧ n' = n) :=
  by simpa only [and_assoc] using two_stages x y n h x' y' n' h'

end Ampheck.Proofs.Concurrent
