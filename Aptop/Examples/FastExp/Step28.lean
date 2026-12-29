import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step28
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := simple₁

def refineP' : Refinement P where
  body := cond (fun s => Even s.y) EvenP OddP
  proof := fast₂

def refinePosP' : Refinement PosP where
  body := cond (fun s => Even s.y) EvenPosP OddP
  proof := fast₆

def refineEvenPosP'' : Refinement EvenPosP where
  body := assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; tick ;; PosP
  proof := by
    intro s s' h
    rw [assignX_seq, assignY_seq, tick_seq] at h
    exact fast₅ s s' (by rw [assignX_seq, assignY_seq]; exact h)

def refineOddP' : Refinement OddP where
  body := assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenP
  proof := fast₄

def refineEvenP : Refinement EvenP where
  body := cond (fun s => s.y = 0) ok EvenPosP
  proof := fast₃

end Aptop.Examples.FastExp.Step28
