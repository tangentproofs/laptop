import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step26
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

/-- The whole program: every specification that is called is refined. -/
theorem correct :
    (Z ⇐ assignZ (fun _ => 1) ;; P) ∧
    (P ⇐ cond (fun s => Even s.y) EvenP OddP) ∧
    (EvenP ⇐ cond (fun s => s.y = 0) ok EvenPosP) ∧
    (OddP ⇐ assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenP) ∧
    (EvenPosP ⇐ assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; PosP) ∧
    (PosP ⇐ cond (fun s => Even s.y) EvenPosP OddP) :=
  ⟨simple₁, fast₂, fast₃, fast₄, fast₅, fast₆⟩

end Aptop.Examples.FastExp.Step26
