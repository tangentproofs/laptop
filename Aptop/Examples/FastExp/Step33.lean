import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step33
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

theorem timeZ :
    T ⇐ assignZ (fun _ => 1) ;; T := time₁

theorem timeP :
    T ⇐ cond (fun s => Even s.y) EvenT OddT := time₂

theorem timeEven :
    EvenT ⇐ cond (fun s => s.y = 0) ok EvenPosT := time₃

theorem timeOdd :
    OddT ⇐ assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenT := by
  intro s s' h ho
  rw [assignZ_seq, assignY_seq] at h
  replace h := h (Nat.Odd.sub_odd ho odd_one)
  simp only [T] at h ⊢
  rw [ite_eq_right ho.pos.ne']
  split_ifs at h with h1
  · rw [h]; exact le_self_add
  · exact h.trans (by gcongr; exact Nat.sub_le _ _)

theorem timeEvenPos :
    EvenPosT ⇐ assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; tick ;; PosT := by
  intro s s' h ⟨he, hy⟩
  rw [assignX_seq, assignY_seq, tick_seq] at h
  have h2 : 2 ≤ s.y := by obtain ⟨k, hk⟩ := he; omega
  have hhalf : 0 < s.y / 2 := by omega
  replace h := h hhalf
  simp only [T] at h ⊢
  rw [ite_eq_right hhalf.ne'] at h
  rw [ite_eq_right hy.ne']
  have hlog : 1 + Nat.log 2 (s.y / 2) = Nat.log 2 s.y := by
    rw [Nat.log_div_base]
    have := Nat.log_pos one_lt_two h2
    omega
  rw [← hlog, Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact h

theorem timePos :
    PosT ⇐ cond (fun s => Even s.y) EvenPosT OddT := time₆

end Aptop.Examples.FastExp.Step33
