import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step15
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := simple₁

def refineP : Refinement P where
  body := cond (fun s => s.y = 0) ok PosP
  proof := simple₂

def refinePosP' : Refinement PosP where
  body := cond (fun s => Even s.y) EvenPosP OddP
  proof := fast₆

def refineEvenPosP : Refinement EvenPosP where
  body := assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; P
  proof := by
    intro s s' h ⟨he, hy⟩
    rw [assignX_seq, assignY_seq] at h
    simp only [P] at h ⊢
    rw [h, mul_self_pow_div_two s.x he]

def refineOddP : Refinement OddP := by sorry

end Aptop.Examples.FastExp.Step15
