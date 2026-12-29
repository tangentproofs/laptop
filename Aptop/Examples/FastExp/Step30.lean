import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step30
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

theorem timeZ :
    T ⇐ assignZ (fun _ => 1) ;; T := by sorry

theorem timeP :
    T ⇐ cond (fun s => Even s.y) EvenT OddT := by sorry

theorem timeEven :
    EvenT ⇐ cond (fun s => s.y = 0) ok EvenPosT := by sorry

theorem timeOdd :
    OddT ⇐ assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenT := by sorry

theorem timeEvenPos :
    EvenPosT ⇐ assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; tick ;; PosT := by sorry

theorem timePos :
    PosT ⇐ cond (fun s => Even s.y) EvenPosT OddT := by sorry

end Aptop.Examples.FastExp.Step30
