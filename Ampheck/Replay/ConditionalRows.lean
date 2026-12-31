import Ampheck.Replay.Sessions
import Ampheck.Replay.Suggestions

/-!
# Replays: the conditional readings of the whole shipped boolean list

What the shipped laws' conditional readings are, and that the pane greys every one
of them. These are the checks of `Ampheck.Replay.Conditional` that survey a whole
law list, not one law. They are a module of their own because the memory that the
kernel uses adds up over the theorems of a file. `lake build AmpheckReplay` builds
them.
-/

namespace Ampheck
namespace Replay

open Expr (var mvar num bin neg)

set_option maxRecDepth 100000

/-- The conditional readings come last in every law the kernel ships with, which
is what makes the dedup keep the reading that needs nothing. -/
theorem conditional_variants_come_last :
    (Laws.boolean ++ Laws.number).all (fun l =>
      l.variants == l.variants.filter (·.premise.isNone)
        ++ l.variants.filter (·.premise.isSome)) = true := by
  simp only [List.all_eq_true, beq_iff_eq]
  exact fun l _ => l.conditional_last

/-- The document of the next three theorems: `x ∧ (y ∧ z)` under the whole shipped
list. -/
def greyedSession : Option Doc :=
  (session.steps
    [.start .boolean .down (bin .and (var "x") (bin .and (var "y") (var "z")))]).toOption

/-- The pane has a conditional row: the monotonicity laws offer one. -/
theorem monotonic_offers_a_conditional_row :
    greyedSession.map (fun d => (d.suggestionsFor (· == "monotonic")).any (·.premise.isSome))
      = some true := by decide +kernel

/-- No match of a conditional reading of any shipped boolean law fixes every
variable of its premise. -/
theorem shipped_boolean_premises_stay_open :
    greyedSession.map premisesStayOpen = some true := by decide +kernel

/-- Every conditional reading the *shipped boolean* laws offer is greyed until a
variable is supplied. A monotonicity or transitivity law relates the line to a
third formula that the line does not determine — `(a ⇒ b) ⇒ (a ∧ c ⇒ b ∧ c)` read
from `a ∧ c` must be told what `b` is — so matching leaves a variable free and the
kernel will not apply it unasked. That is the whole of the duplication guard's
promise: the list a user reads down is the list they read before, and a row that
needs telling says so. Saying it is the dialog box of `Replay.dialog`, which
`Ampheck.Replay.Conditional` checks. -/
theorem shipped_boolean_conditional_readings_are_all_greyed :
    ((session.steps
        [.start .boolean .down (bin .and (var "x") (bin .and (var "y") (var "z")))]).toOption.map
      conditionalRows) = some (true, true) := by
  have row := monotonic_offers_a_conditional_row
  have stay := shipped_boolean_premises_stay_open
  unfold greyedSession at row stay
  revert row stay
  cases (session.steps
    [.start .boolean .down (bin .and (var "x") (bin .and (var "y") (var "z")))]).toOption with
  | none => simp
  | some d =>
      simp only [Option.map_some, Option.some.injEq]
      exact fun row stay => conditionalRows_of_open row stay

end Replay
end Ampheck
