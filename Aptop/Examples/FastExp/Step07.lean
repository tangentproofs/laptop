import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step07
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := simple₁

def refineP : Refinement P where
  body := cond (fun s => s.y = 0) ok PosP
  proof := by
    rintro s s' (⟨hy, h⟩ | ⟨hy, h⟩)
    · have hz : s'.z = s.z := congrArg ES.z h
      simp only [P]
      rw [hz, hy]
      rw [pow_zero, mul_one]
    · beta_reduce at hy
      exact h (Nat.pos_of_ne_zero hy)

def refinePosP : Refinement PosP := by sorry

end Aptop.Examples.FastExp.Step07
