import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step24
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := simple₁

def refineP' : Refinement P where
  body := cond (fun s => Even s.y) EvenP OddP
  proof := by
    rintro s s' (⟨he, h⟩ | ⟨he, h⟩)
    · sorry -- even
    · beta_reduce at he
      sorry -- odd

def refinePosP' : Refinement PosP where
  body := cond (fun s => Even s.y) EvenPosP OddP
  proof := fast₆

def refineEvenPosP' : Refinement EvenPosP where
  body := assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; PosP
  proof := fast₅

def refineOddP' : Refinement OddP where
  body := assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenP
  proof := fast₄

def refineEvenP : Refinement EvenP where
  body := cond (fun s => s.y = 0) ok EvenPosP
  proof := fast₃

end Aptop.Examples.FastExp.Step24
