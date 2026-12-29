import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step23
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
  proof := fast₄

def refineEvenP : Refinement EvenP where
  body := cond (fun s => s.y = 0) ok EvenPosP
  proof := by
    rintro s s' (⟨hy, h⟩ | ⟨hy, h⟩) he
    · rw [h, P, hy, pow_zero, mul_one]
    · beta_reduce at hy
      exact h ⟨he, Nat.pos_of_ne_zero hy⟩

end Aptop.Examples.FastExp.Step23
