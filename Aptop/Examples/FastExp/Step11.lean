import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step11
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
    · sorry -- even
    · beta_reduce at he
      sorry -- odd

def refineEvenPosP : Refinement EvenPosP := by sorry

def refineOddP : Refinement OddP := by sorry

end Aptop.Examples.FastExp.Step11
