import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step31
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

theorem timeZ :
    T ⇐ assignZ (fun _ => 1) ;; T := time₁

theorem timeP :
    T ⇐ cond (fun s => Even s.y) EvenT OddT := time₂

theorem timeEven :
    EvenT ⇐ cond (fun s => s.y = 0) ok EvenPosT := time₃

theorem timeOdd :
    OddT ⇐ assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenT := by sorry

theorem timeEvenPos :
    EvenPosT ⇐ assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; tick ;; PosT := by sorry

theorem timePos :
    PosT ⇐ cond (fun s => Even s.y) EvenPosT OddT := time₆

end Aptop.Examples.FastExp.Step31
