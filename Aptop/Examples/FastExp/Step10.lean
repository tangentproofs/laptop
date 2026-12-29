import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step10
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := simple₁

def refineP : Refinement P where
  body := cond (fun s => s.y = 0) ok PosP
  proof := simple₂

def refinePosP : Refinement PosP where
  body := assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; P
  proof := by
    intro s s' h hy
    rw [assignZ_seq, assignY_seq] at h
    simp only [P] at h ⊢
    rw [h, mul_assoc, mul_pow_sub_one hy.ne']

end Aptop.Examples.FastExp.Step10
