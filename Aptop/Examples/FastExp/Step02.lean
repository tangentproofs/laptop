import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step02
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := by sorry

def refineP : Refinement P := by sorry

end Aptop.Examples.FastExp.Step02
