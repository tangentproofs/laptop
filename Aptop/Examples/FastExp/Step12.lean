import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step12
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := simple₁

def refineP : Refinement P where
  body := cond (fun s => s.y = 0) ok PosP
  proof := simple₂

def refinePosP' : Refinement PosP where
  body := cond (fun s => Even s.y) EvenPosP OddP
  proof := by
    rintro s s' (⟨he, h⟩ | ⟨he, h⟩) hy
    · exact h ⟨he, hy⟩
    · beta_reduce at he
      exact h (Nat.not_even_iff_odd.mp he)

def refineEvenPosP : Refinement EvenPosP := by sorry

def refineOddP : Refinement OddP := by sorry

end Aptop.Examples.FastExp.Step12
