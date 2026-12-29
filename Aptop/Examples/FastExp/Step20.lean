import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step20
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
  proof := fast₅

def refineOddP' : Refinement OddP where
  body := assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenP
  proof := by
    intro s s' h ho
    rw [assignZ_seq, assignY_seq] at h
    dsimp only at h
    have heven : Even (s.y - 1) := by
      sorry -- parity
    replace h := h heven
    simp only [P] at h ⊢
    sorry -- product

def refineEvenP : Refinement EvenP := by sorry

end Aptop.Examples.FastExp.Step20
