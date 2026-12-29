import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step19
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

def refineEvenPosP' : Refinement EvenPosP where
  body := assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; PosP
  proof := by
    intro s s' h ⟨he, hy⟩
    rw [assignX_seq, assignY_seq] at h
    dsimp only at h
    have hhalf : 0 < s.y / 2 := by
      obtain ⟨k, hk⟩ := he
      omega
    replace h := h hhalf
    simp only [P] at h ⊢
    rw [h, mul_self_pow_div_two s.x he]

def refineOddP : Refinement OddP where
  body := assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; P
  proof := by
    intro s s' h ho
    rw [assignZ_seq, assignY_seq] at h
    simp only [P] at h ⊢
    rw [h, mul_assoc, mul_pow_sub_one ho.pos.ne']

end Aptop.Examples.FastExp.Step19
