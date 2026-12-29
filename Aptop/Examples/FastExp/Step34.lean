import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step34
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

/-- Result and time together. -/
abbrev PT : Spec ES := Spec.and P T
/-- `y>0 ⇒ P ∧ T`. -/
abbrev PosPT : Spec ES := guard (fun s => 0 < s.y) PT
/-- `even y ⇒ P ∧ T`. -/
abbrev EvenPT : Spec ES := guard (fun s => Even s.y) PT
/-- `odd y ⇒ P ∧ T`. -/
abbrev OddPT : Spec ES := guard (fun s => Odd s.y) PT
/-- `even y ∧ y>0 ⇒ P ∧ T`. -/
abbrev EvenPosPT : Spec ES := guard (fun s => Even s.y ∧ 0 < s.y) PT

theorem refineZ : Spec.and Z T ⇐ assignZ (fun _ => 1) ;; PT := by
  intro s s' h
  rw [assignZ_seq] at h
  exact ⟨simple₁ s s' (by rw [assignZ_seq]; exact h.1), time₁ s s' (by rw [assignZ_seq]; exact h.2)⟩

theorem refineP : PT ⇐ cond (fun s => Even s.y) EvenPT OddPT := by
  rintro s s' (⟨he, h⟩ | ⟨he, h⟩)
  · exact h he
  · exact h (Nat.not_even_iff_odd.mp he)

theorem refineEven : EvenPT ⇐ cond (fun s => s.y = 0) ok EvenPosPT := by
  rintro s s' (⟨hy, h⟩ | ⟨hy, h⟩) he
  · exact ⟨fast₃ s s' (.inl ⟨hy, h⟩) he, time₃ s s' (.inl ⟨hy, h⟩) he⟩
  · exact h ⟨he, Nat.pos_of_ne_zero hy⟩

theorem refineOdd :
    OddPT ⇐ assignZ (fun s => s.z * s.x) ;; assignY (fun s => s.y - 1) ;; EvenPT := by
  intro s s' h ho
  rw [assignZ_seq, assignY_seq] at h
  exact ⟨fast₄ s s' (by rw [assignZ_seq, assignY_seq]; exact fun c => (h c).1) ho,
    time₄ s s' (by rw [assignZ_seq, assignY_seq]; exact fun c => (h c).2) ho⟩

theorem refineEvenPos :
    EvenPosPT ⇐
      assignX (fun s => s.x * s.x) ;; assignY (fun s => s.y / 2) ;; tick ;; PosPT := by
  intro s s' h he
  rw [assignX_seq, assignY_seq, tick_seq] at h
  exact ⟨fast₅ s s' (by rw [assignX_seq, assignY_seq]; exact fun c => (h c).1) he,
    time₅ s s' (by rw [assignX_seq, assignY_seq, tick_seq]; exact fun c => (h c).2) he⟩

theorem refinePos : PosPT ⇐ cond (fun s => Even s.y) EvenPosPT OddPT := by
  rintro s s' (⟨he, h⟩ | ⟨he, h⟩) hy
  · exact h ⟨he, hy⟩
  · exact h (Nat.not_even_iff_odd.mp he)

end Aptop.Examples.FastExp.Step34
