import Aptop.ProgramTheory.MM.Theory

/-!
# `mm.b4a`, run by its theorems

The theorems of `Aptop.ProgramTheory.MM.Theory` one after the other on the booted
machine: an arena, an allocation, a free. The hypotheses of each hold after the
one before, so they can be met. Then the edge cases of `mm-alloc`'s argument.
-/

namespace Aptop.ProgramTheory.MM

open B4

/-- Ready for a call: well formed, nothing on the stacks, not in the debugger. -/
structure Idle (s : State) : Prop where
  wf : WF s
  ds : dstack s = []
  cs : cstack s = []
  db : getRDB s = 0

theorem Idle.enter {s : State} (h : Idle s) {name : String} {args : List UInt32}
    (ha : args.length ≤ 256) (hn : MM.code.addr name < 65536) :
    Calls (enter s name args) name args [] [] 0 ∧ high (enter s name args) = high s := by
  have := enter_calls (name := name) (args := args) h.wf h.db (by simpa [h.ds] using ha)
    (by simp [h.cs]) hn
  rwa [h.ds, h.cs] at this

/-- An arena of 52 bytes at `0x1000`; then 12 bytes of it, which splits it and
answers `0x100C`; then they are freed. -/
example : ∃ i j k s₁ s₂ s₃,
    s₁ = runN i (enter MM.boot "mm-init" [W 0x1000, W 52]) ∧
    MM.blocks s₁ 9 (getVal s₁.mem (MM.code.addr "mm-heap")).toNat = [⟨40, false⟩] ∧
    s₂ = runN j (enter s₁ "mm-alloc" [W 12]) ∧ dstack s₂ = [0x100C] ∧
    MM.blocks s₂ 9 (getVal s₂.mem (MM.code.addr "mm-heap")).toNat = [⟨12, true⟩, ⟨16, false⟩] ∧
    s₃ = runN k (enter (dpop s₂).2 "mm-free" [0x100C]) ∧ dstack s₃ = [] ∧
    MM.blocks s₃ 9 (getVal s₃.mem (MM.code.addr "mm-heap")).toNat = [⟨12, false⟩, ⟨16, false⟩] := by
  obtain ⟨bw, bd, bc, bdb, bcode⟩ := boot_ready
  have idle₀ : Idle MM.boot := ⟨bw, bd, bc, bdb⟩
  obtain ⟨c₁, m₁⟩ := idle₀.enter (name := "mm-init") (args := [W 0x1000, W 52]) (by simp)
    (by decide +kernel)
  have t52 : toInt32 (W 52) = 52 := by decide
  obtain ⟨i, r₁, h₁, -⟩ := mm_init c₁ (by rw [m₁]; exact bcode) (by omega) (by omega)
    (by rw [t52]; omega) (by simp)
  rw [show MM.init (toInt32 (W 52)) = [⟨40, false⟩] by decide +kernel] at h₁
  have idle₁ : Idle _ := ⟨r₁.wf, r₁.ds, r₁.cs, r₁.db⟩
  obtain ⟨c₂, m₂⟩ := idle₁.enter (name := "mm-alloc") (args := [W 12]) (by simp)
    (by decide +kernel)
  obtain ⟨j, r₂, h₂, -⟩ := mm_alloc c₂ (by rw [m₂]; exact h₁) (by simp) (by simp)
  have hal : allocWord (W 12) [⟨40, false⟩] = (some 0, [⟨12, true⟩, ⟨16, false⟩]) := by
    rw [allocWord, show MM.round (toInt32 (W 12)) = some 12 by decide +kernel]
    simp [MM.alloc, Heap.alloc, Heap.absorb, Heap.claim]
  rw [hal] at r₂ h₂
  have d₂ := r₂.ds
  obtain ⟨-, w₂, -, d₂', s₂⟩ := dpop_same _ [] (W 0x100C) r₂.wf (by rw [d₂]; rfl)
  have idle₂ : Idle _ := ⟨w₂, d₂', s₂.cs.trans r₂.cs, s₂.db.trans r₂.db⟩
  obtain ⟨c₃, m₃⟩ := idle₂.enter (name := "mm-free") (args := [W (0x1000 + 0 + 12)]) (by simp)
    (by decide +kernel)
  obtain ⟨k, r₃, h₃, -⟩ := mm_free (o := 0) (k := 12) (bs := [⟨12, true⟩, ⟨16, false⟩]) c₃
    (by rw [m₃, s₂.high]; exact h₂)
    (by decide +kernel) (by simp)
  exact ⟨i, j, k, _, _, _, rfl, h₁.blocks r₁.wf (by simp), rfl, d₂, h₂.blocks r₂.wf (by simp),
    rfl, r₃.ds, h₃.blocks r₃.wf (by simp [MM.free, Heap.free])⟩

/-! `mm-alloc` of a negative number, or of one too big to round up, fails and
changes no block; `0` is one cell. -/

example (bs : List MM.Blk) : allocWord 0x80000000 bs = (none, bs) := by
  rw [allocWord, show MM.round (toInt32 0x80000000) = none by decide +kernel]
example (bs : List MM.Blk) : allocWord 0xFFFFFFFF bs = (none, bs) := by
  rw [allocWord, show MM.round (toInt32 0xFFFFFFFF) = none by decide +kernel]
example (bs : List MM.Blk) : allocWord 0x7FFFFFFD bs = (none, bs) := by
  rw [allocWord, show MM.round (toInt32 0x7FFFFFFD) = none by decide +kernel]
example (bs : List MM.Blk) : allocWord 0 bs = MM.alloc 4 bs := by
  rw [allocWord, show MM.round (toInt32 0) = some 4 by decide +kernel]
example (bs : List MM.Blk) : allocWord 13 bs = MM.alloc 16 bs := by
  rw [allocWord, show MM.round (toInt32 13) = some 16 by decide +kernel]

/-! An arena with no room for a header is an empty heap. -/

example : MM.init 11 = [] ∧ MM.init (-1) = [] ∧ MM.init 12 = [⟨0, false⟩] := by decide +kernel

end Aptop.ProgramTheory.MM
