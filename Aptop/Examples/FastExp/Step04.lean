import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step04
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

def refineZ : Refinement Z where
  body := assignZ (fun _ => 1) ;; P
  proof := by
    intro s s' h
    rw [assignZ_seq] at h
    simp only [Z, P] at h ⊢
    rw [h, one_mul]

def refineP : Refinement P := by sorry

end Aptop.Examples.FastExp.Step04
