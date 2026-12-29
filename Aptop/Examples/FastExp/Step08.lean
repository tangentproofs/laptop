import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step08
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := simple₁

def refineP : Refinement P where
  body := cond (fun s => s.y = 0) ok PosP
  proof := simple₂

def refinePosP : Refinement PosP where
  body := assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; P
  proof := by sorry

end Aptop.Examples.FastExp.Step08
