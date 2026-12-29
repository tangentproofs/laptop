import Aptop.ProgramTheory.MM.Trace

/-!
# `mm.b4a`, proved

The memory allocator of b4, `b4a/mm.b4a` - the bytes `B4.MM.code` assembles to -
does on the machine what its model `B4.MM.init`, `B4.MM.alloc`, `B4.MM.free`
does on a list of blocks.

`HeapAt m base bs` says that the memory `m` holds the code, and the heap `bs`
from address `base` on: each block a header of 12 bytes and its data, one after
the other. Then, for a machine that calls a routine (`Calls`), there is a number
of steps after which it is back (`Returns`), with

* **`mm_init`**: the heap `MM.init bytes`;
* **`mm_alloc`**: the heap `(MM.alloc k bs).2`, for `k` the size asked for,
  rounded (`MM.round`), and on the stack the address of the data of the block
  `(MM.alloc k bs).1`, or `0` if there is none;
* **`mm_free`**: the heap `MM.free o bs`, for the address of the data of the
  block at `o`; and `mm_free_zero`: `0` is ignored.

Each also says what memory the routine leaves alone. `mm_alloc` changes only its
variables and bytes that were in a free block, so the data in use is safe.

`Trace.lean` runs the code; the proofs here give the traces and the invariants.
`B4.MM.call` runs a routine with the partial `B4.run`, of which nothing can be
proved; `enter_calls` says that the state it runs is a call, for `runN`.
-/

namespace Aptop.ProgramTheory.MM

open B4
open B4.MM (Blk)

/-! ### Words -/

theorem W_toNat {a : Nat} (h : a < 4294967296) : (W a).toNat = a := by simp [W]; omega

theorem W_add (a b : Nat) : W a + W b = W (a + b) := by simp [W]

theorem W_sub {a b : Nat} (h : b ≤ a) (ha : a < 4294967296) : W a - W b = W (a - b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub, W_toNat ha, W_toNat (by omega), W_toNat (by omega)]; omega

theorem W_eq {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : (W a = W b) = (a = b) := by
  apply propext
  rw [← UInt32.toNat_inj, W_toNat ha, W_toNat hb]

theorem W_beq {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    (W a == W b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [W_eq ha hb]

theorem W_zero {a : Nat} (ha : a < 4294967296) : (W a = 0) = (a = 0) :=
  W_eq (b := 0) ha (by decide)

theorem toInt32_W {a : Nat} (h : a < 2147483648) : toInt32 (W a) = a := by
  unfold toInt32; rw [W_toNat (by omega)]; simp; omega

theorem W_lt {a b : Nat} (ha : a < 2147483648) (hb : b < 2147483648) :
    decide (toInt32 (W a) < toInt32 (W b)) = decide (a < b) := by
  rw [toInt32_W ha, toInt32_W hb]; simp

theorem B_nt (b : Bool) : B b ^^^ 0xFFFFFFFF = B (!b) := by cases b <;> decide

theorem B_zero (b : Bool) : (B b = 0) = (b = false) := by cases b <;> decide

theorem word_wr {m : Nat → UInt8} {a b : Nat} {v : UInt32} (h : a + 4 ≤ b ∨ b + 4 ≤ a) :
    word (writeWord m a v) b = word m b := word_writeWord_of_disjoint m a b v h

theorem wr_ne {m : Nat → UInt8} {a i : Nat} {v : UInt32} (h : i < a ∨ a + 4 ≤ i) :
    writeWord m a v i = m i := by
  unfold writeWord
  simp [show i ≠ a by omega, show i ≠ a + 1 by omega, show i ≠ a + 2 by omega,
    show i ≠ a + 3 by omega]

theorem word_congr {m m' : Nat → UInt8} {a : Nat} (h : ∀ i, a ≤ i → i < a + 4 → m' i = m i) :
    word m' a = word m a := by
  unfold word
  rw [h a (by omega) (by omega), h (a + 1) (by omega) (by omega), h (a + 2) (by omega) (by omega),
    h (a + 3) (by omega) (by omega)]

/-! ### The heap in memory -/

/-- The variable `mm-heap`: the first block. -/
scoped notation "HEAP" => 256
/-- The variable `mm-n`: the size wanted. -/
scoped notation "WANT" => 260
/-- The variable `mm-p`: the block in hand. -/
scoped notation "HAND" => 264

/-- The address of the first of `bs`, that starts at `p`: `0` if there is none. -/
def link (p : Nat) : List Blk → Nat
  | [] => 0
  | _ :: _ => p

/-- **The blocks `bs` from address `p` on**: each a header - the next block, the
size of its data, whether it is used - and its data, then the next. -/
def Chain (m : Nat → UInt8) : Nat → List Blk → Prop
  | _, [] => True
  | p, b :: bs => word m p = W (link (p + 12 + b.size) bs) ∧ word m (p + 4) = W b.size ∧
      word m (p + 8) = W (if b.used then 1 else 0) ∧ Chain m (p + 12 + b.size) bs

/-- The bytes that `bs` takes. -/
def span : List Blk → Nat
  | [] => 0
  | b :: bs => 12 + b.size + span bs

/-- **The memory `m` holds the code of `mm.b4a`, and the heap `bs` from `base`
on**, after the code. -/
structure HeapAt (m : Nat → UInt8) (base : Nat) (bs : List Blk) : Prop where
  code : CodeAt m
  lo : END ≤ base
  hi : base + span bs ≤ 65536
  start : word m HEAP = W (link base bs)
  chain : Chain m base bs

/-- Address `i` is in a free block of `bs`, that starts at `p`: in its header or
its data. -/
def FreeIn : Nat → List Blk → Nat → Prop
  | _, [], _ => False
  | p, b :: bs, i => (b.used = false ∧ p ≤ i ∧ i < p + 12 + b.size) ∨ FreeIn (p + 12 + b.size) bs i

/-- From `m` to `m'` only bytes in `F` change. -/
def Only (F : Nat → Prop) (m m' : Nat → UInt8) : Prop := ∀ i, ¬ F i → m' i = m i

theorem Only.refl (F : Nat → Prop) (m : Nat → UInt8) : Only F m m := fun _ _ => rfl

theorem Only.trans {F : Nat → Prop} {m₁ m₂ m₃ : Nat → UInt8} (h₁ : Only F m₁ m₂)
    (h₂ : Only F m₂ m₃) : Only F m₁ m₃ := fun i hi => (h₂ i hi).trans (h₁ i hi)

theorem Only.mono {F G : Nat → Prop} {m m' : Nat → UInt8} (h : Only F m m') (hg : ∀ i, F i → G i) :
    Only G m m' := fun i hi => h i fun hf => hi (hg i hf)

theorem Only.wr {F : Nat → Prop} {m m' : Nat → UInt8} (h : Only F m m') {a : Nat} (v : UInt32)
    (ha : ∀ i, a ≤ i → i < a + 4 → F i) : Only F m (writeWord m' a v) := fun i hi => by
  rw [wr_ne, h i hi]
  by_cases h1 : i < a
  · exact .inl h1
  · by_cases h2 : a + 4 ≤ i
    · exact .inr h2
    · exact absurd (ha i (by omega) (by omega)) hi

theorem Only.word {F : Nat → Prop} {m m' : Nat → UInt8} (h : Only F m m') {a : Nat}
    (ha : ∀ i, a ≤ i → i < a + 4 → ¬ F i) : word m' a = word m a :=
  word_congr fun i h1 h2 => h i (ha i h1 h2)

theorem FreeIn.le : ∀ {bs : List Blk} {p i : Nat}, FreeIn p bs i → p ≤ i
  | b :: bs, p, i, h => by
    rcases h with h | h
    · exact h.2.1
    · have := FreeIn.le h; omega

theorem Chain.congr {m m' : Nat → UInt8} : ∀ {bs : List Blk} {p : Nat}, Chain m p bs →
    (∀ i, p ≤ i → i < p + span bs → m' i = m i) → Chain m' p bs
  | [], _, _, _ => trivial
  | b :: bs, p, ⟨h1, h2, h3, h4⟩, h => by
    simp only [span] at h
    exact ⟨by rw [← h1]; exact word_congr fun i _ _ => h i (by omega) (by omega),
      by rw [← h2]; exact word_congr fun i _ _ => h i (by omega) (by omega),
      by rw [← h3]; exact word_congr fun i _ _ => h i (by omega) (by omega),
      h4.congr fun i _ _ => h i (by omega) (by omega)⟩

theorem Chain.wr {m : Nat → UInt8} {bs : List Blk} {p : Nat} (h : Chain m p bs) {a : Nat}
    (v : UInt32) (ha : a + 4 ≤ p) : Chain (writeWord m a v) p bs :=
  h.congr fun _ _ _ => wr_ne (by omega)

theorem link_le (p : Nat) (bs : List Blk) : link p bs ≤ p := by cases bs <;> simp [link]

theorem link_cons (p : Nat) (b : Blk) (bs : List Blk) : link p (b :: bs) = p := rfl

theorem span_append : ∀ as bs : List Blk, span (as ++ bs) = span as + span bs
  | [], bs => by simp [span]
  | a :: as, bs => by simp only [List.cons_append, span, span_append as bs]; omega

/-! ### The model -/

theorem absorb_nil (S : Nat) : MM.absorb S [] = (S, []) := by simp [MM.absorb, Heap.absorb]

theorem absorb_used (S : Nat) {b : Blk} (bs : List Blk) (h : b.used = true) :
    MM.absorb S (b :: bs) = (S, b :: bs) := by simp [MM.absorb, Heap.absorb, h]

theorem absorb_free (S : Nat) {b : Blk} (bs : List Blk) (h : b.used = false) :
    MM.absorb S (b :: bs) = MM.absorb (S + 12 + b.size) bs := by simp [MM.absorb, Heap.absorb, h]

theorem absorb_len (S : Nat) (bs : List Blk) : (MM.absorb S bs).2.length ≤ bs.length :=
  Heap.absorb_length 12 S bs

/-- Merging keeps the span. -/
theorem absorb_span : ∀ (S : Nat) (bs : List Blk),
    (MM.absorb S bs).1 + span (MM.absorb S bs).2 = S + span bs
  | S, [] => by simp [absorb_nil, span]
  | S, b :: bs => by
    cases h : b.used
    · rw [absorb_free S bs h, absorb_span]; simp only [span]; omega
    · rw [absorb_used S bs h]

/-- What is free after merging was free before. -/
theorem absorb_freeIn {p i : Nat} : ∀ (S : Nat) (bs : List Blk),
    FreeIn p (⟨(MM.absorb S bs).1, false⟩ :: (MM.absorb S bs).2) i → FreeIn p (⟨S, false⟩ :: bs) i
  | S, [], h => by rwa [absorb_nil] at h
  | S, b :: bs, h => by
    cases hu : b.used
    · rw [absorb_free S bs hu] at h
      have := absorb_freeIn (S + 12 + b.size) bs h
      simp only [FreeIn, true_and, hu] at this ⊢
      rcases this with h | h
      · omega
      · rw [show p + 12 + (S + 12 + b.size) = p + 12 + S + 12 + b.size by omega] at h
        exact .inr (.inr h)
    · rwa [absorb_used S bs hu] at h

theorem claim_span {n S : Nat} (_ : n ≤ S) : span (MM.claim n S) = 12 + S := by
  unfold MM.claim Heap.claim; split <;> simp only [span] <;> omega

theorem alloc_nil (n : Nat) : MM.alloc n [] = (none, []) := by simp [MM.alloc, Heap.alloc]

theorem alloc_used (n : Nat) {b : Blk} (bs : List Blk) (h : b.used = true) :
    MM.alloc n (b :: bs) =
      ((MM.alloc n bs).1.map (· + 12 + b.size), b :: (MM.alloc n bs).2) := by
  rw [MM.alloc, Heap.alloc]; simp [h]

theorem alloc_take (n : Nat) {b : Blk} (bs : List Blk) (h : b.used = false)
    (hn : n ≤ (MM.absorb b.size bs).1) : MM.alloc n (b :: bs) =
      (some 0, MM.claim n (MM.absorb b.size bs).1 ++ (MM.absorb b.size bs).2) := by
  rw [MM.alloc, Heap.alloc]; simp [h, hn]

theorem alloc_skip (n : Nat) {b : Blk} (bs : List Blk) (h : b.used = false)
    (hn : ¬ n ≤ (MM.absorb b.size bs).1) : MM.alloc n (b :: bs) =
      ((MM.alloc n (MM.absorb b.size bs).2).1.map (· + 12 + (MM.absorb b.size bs).1),
        ⟨(MM.absorb b.size bs).1, false⟩ :: (MM.alloc n (MM.absorb b.size bs).2).2) := by
  rw [MM.alloc, Heap.alloc]; simp [h, hn]

/-- Allocation keeps a heap with blocks one with blocks. -/
theorem link_alloc (n p : Nat) (bs : List Blk) : link p (MM.alloc n bs).2 = link p bs := by
  cases bs with
  | nil => rw [alloc_nil]
  | cons b bs =>
    cases hu : b.used
    · by_cases hn : n ≤ (MM.absorb b.size bs).1
      · rw [alloc_take n bs hu hn]
        unfold MM.claim Heap.claim; split <;> rfl
      · rw [alloc_skip n bs hu hn]; rfl
    · rw [alloc_used n bs hu]; rfl

/-- Allocation keeps the span: the blocks still fill the arena. -/
theorem alloc_span (n : Nat) : ∀ bs : List Blk, span (MM.alloc n bs).2 = span bs
  | [] => by rw [alloc_nil]
  | b :: bs => by
    have hlen := absorb_len b.size bs
    have ha := absorb_span b.size bs
    cases hu : b.used
    · by_cases hn : n ≤ (MM.absorb b.size bs).1
      · rw [alloc_take n bs hu hn, span_append, claim_span hn]; simp only [span]; omega
      · have ih := alloc_span n (MM.absorb b.size bs).2
        rw [alloc_skip n bs hu hn]; simp only [span]; omega
    · have ih := alloc_span n bs
      rw [alloc_used n bs hu]; simp only [span]; omega
termination_by bs => bs.length
decreasing_by all_goals simp only [List.length_cons]; omega

/-- **What `mm-alloc` gives is a block** of the new heap, of at least the size
asked for: `mm-free` may be called with it. -/
theorem alloc_size {n o : Nat} : ∀ {bs : List Blk}, (MM.alloc n bs).1 = some o →
    ∃ k, n ≤ k ∧ MM.size o (MM.alloc n bs).2 = some k
  | [], h => by simp [alloc_nil] at h
  | b :: bs, h => by
    have hlen := absorb_len b.size bs
    cases hu : b.used
    · by_cases hn : n ≤ (MM.absorb b.size bs).1
      · rw [alloc_take n bs hu hn] at h ⊢
        obtain rfl : 0 = o := by simpa using h
        unfold MM.claim Heap.claim
        split
        · exact ⟨n, Nat.le_refl _, by simp [MM.size, Heap.sizeAt]⟩
        · exact ⟨_, hn, by simp [MM.size, Heap.sizeAt]⟩
      · rw [alloc_skip n bs hu hn] at h ⊢
        obtain ⟨o', h', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨k, hk, hs⟩ := alloc_size h'
        refine ⟨k, hk, ?_⟩
        simp only [MM.size, Heap.sizeAt] at hs ⊢
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show ∀ S, o' + 12 + S - 12 - S = o' by omega]
        exact hs
    · rw [alloc_used n bs hu] at h ⊢
      obtain ⟨o', h', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨k, hk, hs⟩ := alloc_size h'
      refine ⟨k, hk, ?_⟩
      simp only [MM.size, Heap.sizeAt] at hs ⊢
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show o' + 12 + b.size - 12 - b.size = o' by omega]
      exact hs
termination_by bs => bs.length
decreasing_by all_goals simp only [List.length_cons]; omega

/-! ### Running the code -/

/-- Compute the weakest precondition of a trace, with what is known of the
memory, and prove that its steps can be done. -/
syntax "run_trace" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run_trace [$ls,*]) => `(tactic|
      (simp (disch := omega) only [wp, I.wp, push, ne_eq, decide_true, decide_false,
          decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false', reduceCtorEq,
          not_false_eq_true, not_true_eq_false, true_and, and_true, W_toNat, W_add,
          W_sub, W_beq, W_lt,
          W_zero, B_nt, B_zero, word_writeWord_self, word_wr, link_cons, $ls,*]
       repeat' (first
         | with_reducible (refine And.intro ?_ ?_)
         | (intro (_ : CodeAt _))
         | (simp only [List.length_cons]; omega)
         | omega
         | (simp; done)
         | (simp; omega))))

/-- `@name`. -/
abbrev get (a : Nat) : List I := [.li a, .ri]

/-- **`mm-merge`** absorbs the free blocks after the block in hand. -/
theorem merge_reaches {p : Nat} {ds cs : List UInt32} (hp : END ≤ p) (hd : ds.length + 4 ≤ 256) :
    ∀ (bs : List Blk) (S : Nat) (m : Nat → UInt8), CodeAt m → word m HAND = W p →
      Chain m p (⟨S, false⟩ :: bs) → p + span (⟨S, false⟩ :: bs) ≤ 65536 →
      Reaches ⟨309, ds, W 557 :: cs, m, true⟩ fun c => ∃ m', c = ⟨557, ds, cs, m', true⟩ ∧
        CodeAt m' ∧ Chain m' p (⟨(MM.absorb S bs).1, false⟩ :: (MM.absorb S bs).2) ∧
        Only (FreeIn p (⟨S, false⟩ :: bs)) m m'
  | [], S, m, hm, h264, hc, hs => by
    obtain ⟨c1, c2, c3, -⟩ := id hc
    simp only [link] at c1
    refine .trace 557 (get HAND ++ [.ri, .du, .bz 327, .bz 372, .rt 557]) (by decide +kernel)
      (by omega) hm ?_
    simp only [span] at hs
    simp only [get, List.cons_append, List.nil_append]
    run_trace [h264, c1]
    exact .done ⟨m, rfl, hm, by rwa [absorb_nil], .refl _ _⟩
  | b :: bs, S, m, hm, h264, hc, hs => by
    obtain ⟨c1, c2, c3, d1, d2, d3, d4⟩ := id hc
    dsimp only at c1 c2 c3 d1 d2 d3 d4
    simp only [span] at hs
    simp only [link] at c1
    have hl := link_le (p + 12 + S + 12 + b.size) bs
    cases hu : b.used
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at d3
      refine .trace 309 (get HAND ++ [.ri, .du, .bnz, .lb 8, .ad, .ri, .c0, .eq, .hp 327, .bnz] ++
        get HAND ++ [.ri, .du, .c4, .ad, .ri, .lb 12, .ad] ++ get HAND ++ [.c4, .ad, .ri, .ad] ++
        get HAND ++ [.c4, .ad, .wi, .ri] ++ get HAND ++ [.wi, .hp 309]) (by decide +kernel)
        (by omega) hm ?_
      simp only [get, List.cons_append, List.nil_append]
      run_trace [h264, c1, c2, d1, d2, d3]
      rename_i hm'
      have ih := merge_reaches (cs := cs) hp hd bs (S + 12 + b.size) _ hm'
        (by simp (disch := omega) only [word_wr, h264])
        (by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [word_writeWord_self]; congr 2; simp only; omega
          · rw [word_wr (by omega), word_writeWord_self]; congr 1; simp only; omega
          · rw [word_wr (by omega), word_wr (by omega), c3]
          · have := (d4.wr (W (b.size + 12 + S)) (a := p + 4) (by omega)).wr
              (W (link (p + 12 + S + 12 + b.size) bs)) (a := p) (by omega)
            simpa only [show p + 12 + (S + 12 + b.size) = p + 12 + S + 12 + b.size by omega]
              using this)
        (by simp only [span]; omega)
      refine ih.mono ?_
      rintro _ ⟨m', rfl, h1, h2, h3⟩
      refine ⟨m', rfl, h1, by rwa [absorb_free S bs hu], ?_⟩
      refine Only.trans (((Only.refl _ m).wr _ ?_).wr _ ?_) (h3.mono ?_)
      · intro i _ _; exact .inl ⟨rfl, by omega, by simp only; omega⟩
      · intro i _ _; exact .inl ⟨rfl, by omega, by simp only; omega⟩
      · intro i hi
        have := absorb_freeIn (p := p) (i := i) S (b :: bs)
        simp only [FreeIn, true_and, hu] at hi ⊢
        rcases hi with h | h
        · omega
        · rw [show p + 12 + (S + 12 + b.size) = p + 12 + S + 12 + b.size by omega] at h
          exact .inr (.inr h)
    · simp only [hu, ↓reduceIte] at d3
      refine .trace 557 (get HAND ++ [.ri, .du, .bnz, .lb 8, .ad, .ri, .c0, .eq, .hp 327, .bz 372,
        .rt 557]) (by decide +kernel) (by omega) hm ?_
      simp only [get, List.cons_append, List.nil_append]
      run_trace [h264, c1, d3]
      exact .done ⟨m, rfl, hm, by rwa [absorb_used S bs hu], .refl _ _⟩

/-- **`mm-claim`** takes the block in hand, and splits off the rest. -/
theorem claim_reaches {p S n : Nat} {ds cs : List UInt32} {bs : List Blk} {m : Nat → UInt8}
    (hp : END ≤ p) (hd : ds.length + 5 ≤ 256) (hm : CodeAt m) (h264 : word m HAND = W p)
    (h260 : word m WANT = W n) (hn : n ≤ S) (hc : Chain m p (⟨S, false⟩ :: bs))
    (hs : p + span (⟨S, false⟩ :: bs) ≤ 65536) :
    Reaches ⟨373, ds, W 581 :: cs, m, true⟩ fun c => ∃ m', c = ⟨581, ds, cs, m', true⟩ ∧
      CodeAt m' ∧ Chain m' p (MM.claim n S ++ bs) ∧
      Only (fun i => p ≤ i ∧ i < p + 12 + S) m m' := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  dsimp only at c1 c2 c3 c4
  simp only [span] at hs
  have hl := link_le (p + 12 + S) bs
  by_cases hsp : n + 28 ≤ S
  · refine .trace 581 (get HAND ++ [.c4, .ad, .ri] ++ get WANT ++ [.sb, .lb 28, .lt, .nt, .bnz] ++
      get HAND ++ [.lb 12, .ad] ++ get WANT ++ [.ad] ++ get HAND ++ [.ri, .ov, .wi] ++
      get HAND ++ [.c4, .ad, .ri] ++ get WANT ++ [.sb, .lb 12, .sb, .ov, .c4, .ad, .wi] ++
      [.c0, .ov, .lb 8, .ad, .wi] ++ get HAND ++ [.wi] ++ get WANT ++ get HAND ++
      [.c4, .ad, .wi] ++ [.c1] ++ get HAND ++ [.lb 8, .ad, .wi, .rt 581]) (by decide +kernel)
      (by omega) hm ?_
    simp only [get, List.cons_append, List.nil_append]
    run_trace [h264, h260, c1, c2]
    rename_i hm'
    refine .done ⟨_, rfl, hm', ?_, ?_⟩
    · have hcl : MM.claim n S = [⟨n, true⟩, ⟨S - n - 12, false⟩] := by
        simp [MM.claim, Heap.claim, hsp]
      rw [hcl]
      simp only [List.cons_append, List.nil_append, Chain, link_cons]
      simp (disch := omega) only [word_wr, word_writeWord_self, ↓reduceIte, Bool.false_eq_true,
        true_and, show p + 12 + n + 12 + (S - n - 12) = p + 12 + S by omega]
      refine c4.congr fun i _ _ => ?_
      simp (disch := omega) only [wr_ne]
    · refine ((((((Only.refl _ m).wr _ ?_).wr _ ?_).wr _ ?_).wr _ ?_).wr _ ?_).wr _ ?_ <;>
        (intro i _ _; omega)
  · refine .trace 581 (get HAND ++ [.c4, .ad, .ri] ++ get WANT ++ [.sb, .lb 28, .lt, .nt, .bz 471,
      .c1] ++ get HAND ++ [.lb 8, .ad, .wi, .rt 581]) (by decide +kernel) (by omega) hm ?_
    simp only [get, List.cons_append, List.nil_append]
    run_trace [h264, h260, c1, c2]
    rename_i hm'
    refine .done ⟨_, rfl, hm', ?_, ?_⟩
    · have hcl : MM.claim n S = [⟨S, true⟩] := by simp [MM.claim, Heap.claim, hsp]
      rw [hcl]
      simp only [List.cons_append, List.nil_append, Chain]
      simp (disch := omega) only [word_wr, word_writeWord_self, ↓reduceIte, true_and, c1, c2]
      refine c4.congr fun i _ _ => ?_
      simp (disch := omega) only [wr_ne]
    · refine (Only.refl _ m).wr _ ?_
      intro i _ _; omega

/-- What `mm-alloc` answers, for the block at offset `o` of the heap at `p`: the
address of its data, or `0`. -/
def answer (p : Nat) : Option Nat → UInt32
  | none => W 0
  | some o => W (p + o + 12)

theorem answer_shift (p k : Nat) (o : Option Nat) :
    answer p (o.map (· + 12 + k)) = answer (p + 12 + k) o := by
  cases o with
  | none => rfl
  | some o => simp only [Option.map_some, answer]; congr 1; omega

/-- **The search of `mm-alloc`**: its loop, from the block in hand on. -/
theorem search_reaches {n : Nat} {ds cs : List UInt32} {r : UInt32} (hn : n < 2147483648)
    (hd : ds.length + 5 ≤ 256) (hcs : cs.length + 2 ≤ 256) (hr : r = 0 ∨ 256 ≤ r.toNat) :
    ∀ (bs : List Blk) (p : Nat) (m : Nat → UInt8), END ≤ p → CodeAt m →
      word m HAND = W (link p bs) → word m WANT = W n → Chain m p bs → p + span bs ≤ 65536 →
      Reaches ⟨530, ds, r :: cs, m, true⟩ fun c => c.ds = answer p (MM.alloc n bs).1 :: ds ∧
        c.cs = cs ∧ Back r c ∧ CodeAt c.m ∧ Chain c.m p (MM.alloc n bs).2 ∧
        Only (fun i => (HAND ≤ i ∧ i < HAND + 4) ∨ FreeIn p bs i) m c.m
  | [], p, m, hp, hm, h264, h260, hc, hs => by
    simp only [link] at h264
    refine .trace 607 (get HAND ++ [.bz 606, .c0]) (by decide +kernel) (by omega) hm ?_
    simp only [get, List.cons_append, List.nil_append]
    run_trace [h264]
    refine .ret (by decide +kernel) (by omega) (by omega) hm hr ?_
    rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hb
    rw [alloc_nil]
    exact ⟨rfl, rfl, hb, hm, trivial, .refl _ _⟩
  | b :: bs, p, m, hp, hm, h264, h260, hc, hs => by
    obtain ⟨c1, c2, c3, c4⟩ := id hc
    simp only [span] at hs
    simp only [link] at h264
    have hl := link_le (p + 12 + b.size) bs
    cases hu : b.used
    · -- a free block: merge it with those after it
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at c3
      have hb : b = ⟨b.size, false⟩ := by rw [← hu]
      refine .trace 309 (get HAND ++ [.bnz] ++ get HAND ++ [.lb 8, .ad, .ri, .c0, .eq, .bnz,
        .cl 309 557]) (by decide +kernel) (by omega) hm ?_
      simp only [get, List.cons_append, List.nil_append]
      run_trace [h264, c3]
      refine (merge_reaches hp (by omega) bs b.size m hm h264 (by rwa [← hb])
        (by simp only [span]; omega)).bind ?_
      rintro _ ⟨m₁, rfl, hm₁, hc₁, ho₁⟩
      have hvar : ∀ a, a + 4 ≤ END → word m₁ a = word m a := fun a ha =>
        ho₁.word fun i _ _ hf => by have := hf.le; omega
      have g264 : word m₁ HAND = W p := by rw [hvar _ (by omega), h264]
      have g260 : word m₁ WANT = W n := by rw [hvar _ (by omega), h260]
      have hspan := absorb_span b.size bs
      have hfree : ∀ i, FreeIn p (⟨(MM.absorb b.size bs).1, false⟩ :: (MM.absorb b.size bs).2) i →
          FreeIn p (b :: bs) i := fun i hi => by
        rw [hb]; exact absorb_freeIn b.size bs hi
      have hlen := absorb_len b.size bs
      rw [← hb] at ho₁
      by_cases hfit : n ≤ (MM.absorb b.size bs).1
      · -- big enough: claim it
        rw [alloc_take n bs hu hfit]
        generalize MM.absorb b.size bs = q at *
        obtain ⟨S, bs'⟩ := q
        dsimp only at *
        obtain ⟨e1, e2, e3, e4⟩ := id hc₁
        dsimp only at e1 e2 e3 e4
        refine .trace 373 (get HAND ++ [.c4, .ad, .ri] ++ get WANT ++ [.lt, .nt, .bnz,
          .cl 373 581]) (by decide +kernel) (by omega) hm₁ ?_
        simp only [get, List.cons_append, List.nil_append]
        run_trace [g264, g260, e2]
        refine (claim_reaches hp hd hm₁ g264 g260 hfit hc₁ (by simp only [span]; omega)).bind ?_
        rintro _ ⟨m₂, rfl, hm₂, hc₂, ho₂⟩
        have k264 : word m₂ HAND = W p := by
          rw [ho₂.word fun i _ _ hf => by omega, g264]
        refine .trace 590 (get HAND ++ [.lb 12, .ad]) (by decide +kernel) (by omega) hm₂ ?_
        simp only [get, List.cons_append, List.nil_append]
        run_trace [k264]
        refine .ret (by decide +kernel) (by omega) (by omega) hm₂ hr ?_
        rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hbk
        exact ⟨rfl, rfl, hbk, hm₂, hc₂, (ho₁.trans (ho₂.mono fun i hi =>
          hfree i (.inl ⟨rfl, hi.1, hi.2⟩))).mono fun i hi => .inr hi⟩
      · -- too small: go on with the next
        rw [alloc_skip n bs hu hfit]
        have ih := search_reaches (cs := cs) hn hd hcs hr (MM.absorb b.size bs).2
          (p + 12 + (MM.absorb b.size bs).1)
        generalize MM.absorb b.size bs = q at *
        obtain ⟨S, bs'⟩ := q
        dsimp only at *
        obtain ⟨e1, e2, e3, e4⟩ := id hc₁
        dsimp only at e1 e2 e3 e4
        have hl' := link_le (p + 12 + S) bs'
        refine .trace 530 (get HAND ++ [.c4, .ad, .ri] ++ get WANT ++ [.lt, .nt, .bz 591] ++
          get HAND ++ [.ri, .li HAND, .wi, .hp 530]) (by decide +kernel) (by omega) hm₁ ?_
        simp only [get, List.cons_append, List.nil_append]
        run_trace [g264, g260, e1, e2]
        rename_i hm₂
        refine (ih _ (by omega) hm₂ (by rw [word_writeWord_self])
          (by rw [word_wr (by omega), g260]) (e4.wr _ (by omega)) (by omega)).mono ?_
        rintro ⟨ip, ds', cs', m', on⟩ ⟨rfl, rfl, hbk, hm₃, hc₃, ho₃⟩
        dsimp only at hm₃ hc₃ ho₃ ⊢
        refine ⟨by rw [answer_shift], rfl, hbk, hm₃, ?_, ?_⟩
        · have hk : ∀ i, p ≤ i → i < p + 12 → m' i = m₁ i := fun i _ _ => by
            rw [ho₃ i (by rintro (h | h); · omega
                          · have := h.le; omega), wr_ne (by omega)]
          refine ⟨?_, ?_, ?_, hc₃⟩
          · rw [link_alloc, ← e1]; exact word_congr fun i _ _ => hk i (by omega) (by omega)
          · rw [← e2]; exact word_congr fun i _ _ => hk i (by omega) (by omega)
          · rw [← e3]; exact word_congr fun i _ _ => hk i (by omega) (by omega)
        · refine ((ho₁.mono fun i hi => .inr hi).wr _ fun i _ _ => .inl ⟨by omega, by omega⟩).trans
            (ho₃.mono ?_)
          rintro i (h | h)
          · exact .inl h
          · exact .inr (hfree i (.inr h))
    · -- a used block: go on with the next
      simp only [hu, ↓reduceIte] at c3
      rw [alloc_used n bs hu]
      refine .trace 530 (get HAND ++ [.bnz] ++ get HAND ++ [.lb 8, .ad, .ri, .c0, .eq, .bz 591] ++
        get HAND ++ [.ri, .li HAND, .wi, .hp 530]) (by decide +kernel) (by omega) hm ?_
      simp only [get, List.cons_append, List.nil_append]
      run_trace [h264, c1, c3]
      rename_i hm₂
      refine (search_reaches (cs := cs) hn hd hcs hr bs (p + 12 + b.size) _ (by omega) hm₂
        (by rw [word_writeWord_self]) (by rw [word_wr (by omega), h260]) (c4.wr _ (by omega))
        (by omega)).mono ?_
      rintro ⟨ip, ds', cs', m', on⟩ ⟨rfl, rfl, hbk, hm₃, hc₃, ho₃⟩
      dsimp only at hm₃ hc₃ ho₃ ⊢
      refine ⟨by rw [answer_shift], rfl, hbk, hm₃, ?_, ?_⟩
      · have hk : ∀ i, p ≤ i → i < p + 12 → m' i = m i := fun i _ _ => by
          rw [ho₃ i (by rintro (h | h); · omega
                        · have := h.le; omega), wr_ne (by omega)]
        refine ⟨?_, ?_, ?_, hc₃⟩
        · rw [link_alloc, ← c1]; exact word_congr fun i _ _ => hk i (by omega) (by omega)
        · rw [← c2]; exact word_congr fun i _ _ => hk i (by omega) (by omega)
        · simp only [hu, ↓reduceIte]
          rw [← c3]; exact word_congr fun i _ _ => hk i (by omega) (by omega)
      · refine ((Only.refl _ m).wr _ fun i _ _ => .inl ⟨by omega, by omega⟩).trans (ho₃.mono ?_)
        rintro i (h | h)
        · exact .inl h
        · exact .inr (.inr h)
termination_by bs => bs.length
decreasing_by all_goals simp only [List.length_cons]; omega

/-! ### The routines -/

/-- **`mm-init`** makes the arena one free block, or an empty heap. -/
theorem init_reaches {base : Nat} {x : UInt32} {ds cs : List UInt32} {r : UInt32}
    {m : Nat → UInt8} (hm : CodeAt m) (hp : END ≤ base) (hs : base ≤ 65536)
    (hs' : base + toInt32 x ≤ 65536) (hd : ds.length + 5 ≤ 256) (hr : r = 0 ∨ 256 ≤ r.toNat) :
    Reaches ⟨268, x :: W base :: ds, r :: cs, m, true⟩ fun c => c.ds = ds ∧ c.cs = cs ∧
      Back r c ∧ HeapAt c.m base (MM.init (toInt32 x)) ∧
      Only (fun i => (HEAP ≤ i ∧ i < HEAP + 4) ∨
        (12 ≤ toInt32 x ∧ base ≤ i ∧ i < base + 12)) m c.m := by
  have h12 : toInt32 (W 12) = 12 := by decide
  by_cases hx : toInt32 x < 12
  · have hl : decide (toInt32 x < toInt32 (W 12)) = true := by simpa [h12] using hx
    refine .trace 283 [.du, .lb 12, .lt, .bnz, .zp, .zp, .c0, .li HEAP, .wi] (by decide +kernel)
      (by omega) hm ?_
    run_trace [hl]
    rename_i hm'
    refine .ret (by decide +kernel) (by omega) (by omega) hm' hr ?_
    rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hbk
    have hi : MM.init (toInt32 x) = [] := by simp [MM.init, Heap.init, hx]
    rw [hi]
    exact ⟨rfl, rfl, hbk, ⟨hm', hp, by simpa [span] using hs, word_writeWord_self _ _ _, trivial⟩,
      (Only.refl _ m).wr _ fun i _ _ => .inl ⟨by omega, by omega⟩⟩
  · have hv : x = W x.toNat := by simp [W]
    have hv31 : x.toNat < 2147483648 := by
      unfold toInt32 at hx; have := x.toNat_lt; simp only at hx; split at hx <;> omega
    generalize x.toNat = v at *
    subst hv
    rw [toInt32_W hv31] at hx hs' ⊢
    refine .trace 308 [.du, .lb 12, .lt, .bz 284, .lb 12, .sb, .ov, .li HEAP, .wi, .ov, .c4, .ad,
      .wi, .du, .c0, .sw, .wi, .c0, .sw, .lb 8, .ad, .wi] (by decide +kernel) (by omega) hm ?_
    run_trace []
    rename_i hm'
    refine .ret (by decide +kernel) (by omega) (by omega) hm' hr ?_
    rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hbk
    have hi : MM.init (v : Int) = [⟨v - 12, false⟩] := by
      have h1 : ¬ (v : Int) < 12 := hx
      have h2 : ((v : Int) - 12).toNat = v - 12 := by omega
      simp [MM.init, Heap.init, h1, h2]
    rw [hi]
    refine ⟨rfl, rfl, hbk, ⟨hm', hp, by simp only [span]; omega, ?_, ?_⟩, ?_⟩
    · simp (disch := omega) only [word_wr, word_writeWord_self, link]
    · simp only [Chain, link]
      simp (disch := omega) [word_wr, word_writeWord_self]
    · refine ((((Only.refl _ m).wr _ ?_).wr _ ?_).wr _ ?_).wr _ ?_ <;> (intro i _ _; omega)

/-- **`mm-alloc`, on the blocks, from the number on the stack**: none if it is
negative or cannot be rounded, else `MM.alloc` of the rounded size. -/
def allocWord (x : UInt32) (bs : List Blk) : Option Nat × List Blk :=
  match MM.round (toInt32 x) with
  | some k => MM.alloc k bs
  | none => (none, bs)

theorem and_mask {a : Nat} (h : a < 4294967296) : W a &&& 0xFFFFFFFC = W (a / 4 * 4) := by
  have key : ∀ x : UInt32, x &&& 0xFFFFFFFC = x / 4 * 4 := by intro x; bv_decide
  rw [key]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mul, UInt32.toNat_div, W_toNat h, W_toNat (by omega)]
  simp; omega

/-- What `mm-alloc` leaves alone: all but its variables and the free blocks. -/
abbrev AllocIn (base : Nat) (bs : List Blk) (i : Nat) : Prop :=
  (WANT ≤ i ∧ i < HAND + 4) ∨ FreeIn base bs i

/-- `mm-alloc`, from where the size asked for is at least `1`. -/
theorem round_reaches {base v : Nat} {bs : List Blk} {ds cs : List UInt32} {r : UInt32}
    {m : Nat → UInt8} (h : HeapAt m base bs) (hv : 1 ≤ v) (hv31 : v < 2147483648)
    (hd : ds.length + 5 ≤ 256) (hcs : cs.length + 2 ≤ 256) (hr : r = 0 ∨ 256 ≤ r.toNat) :
    Reaches ⟨498, W v :: ds, r :: cs, m, true⟩ fun c =>
      c.ds = answer base (allocWord (W v) bs).1 :: ds ∧ c.cs = cs ∧ Back r c ∧
      HeapAt c.m base (allocWord (W v) bs).2 ∧ Only (AllocIn base bs) m c.m := by
  have hm := h.code
  have hmask := and_mask (a := v + 3) (by omega)
  have hround : MM.round (toInt32 (W v)) =
      if (v + 3) / 4 * 4 < 2147483648 then some ((v + 3) / 4 * 4) else none := by
    rw [toInt32_W hv31]
    simp only [MM.round, Int.toNat_natCast, show max v 1 = v by omega,
      show ¬ (v : Int) < 0 by omega, ↓reduceIte]
  unfold allocWord
  rw [hround]
  generalize hk : (v + 3) / 4 * 4 = k at *
  by_cases hk31 : k < 2147483648
  · simp only [hk31, ↓reduceIte]
    refine .trace 530 [.lb 3, .ad, .ls 0xFFFFFFFC, .an, .du, .c0, .lt, .bz 512, .li WANT, .wi,
      .li HEAP, .ri, .li HAND, .wi] (by decide +kernel) (by omega) hm ?_
    run_trace [hmask, h.start]
    rename_i hm'
    have ho : Only (fun i => WANT ≤ i ∧ i < HAND + 4) m
        (writeWord (writeWord m WANT (W k)) HAND (W (link base bs))) :=
      ((Only.refl _ m).wr _ fun i _ _ => ⟨by omega, by omega⟩).wr _ fun i _ _ =>
        ⟨by omega, by omega⟩
    have hlo := h.lo
    refine (search_reaches (cs := cs) hk31 hd hcs hr bs base _ hlo hm' (word_writeWord_self _ _ _)
      (by simp (disch := omega) only [word_wr, word_writeWord_self])
      (h.chain.congr fun i _ _ => ho i (by omega)) h.hi).mono ?_
    rintro ⟨ip, ds', cs', m', on⟩ ⟨rfl, rfl, hbk, hm₃, hc₃, ho₃⟩
    dsimp only at hm₃ hc₃ ho₃ ⊢
    have hall : Only (AllocIn base bs) m m' := (ho.mono fun i hi => .inl hi).trans
      (ho₃.mono fun i hi => hi.imp (fun h => ⟨by omega, h.2⟩) id)
    refine ⟨rfl, rfl, hbk, ⟨hm₃, hlo, by rw [alloc_span]; exact h.hi, ?_, hc₃⟩, hall⟩
    rw [link_alloc, ← h.start]
    refine hall.word fun i _ _ hf => ?_
    rcases hf with hf | hf
    · omega
    · have := hf.le; omega
  · simp only [hk31, ↓reduceIte]
    have hneg : decide (toInt32 (W k) < toInt32 (W 0)) = true := by
      have h0 : toInt32 (W 0) = 0 := by decide
      rw [h0, decide_eq_true_eq]
      unfold toInt32; rw [W_toNat (by omega)]; simp only; split <;> omega
    refine .trace 511 [.lb 3, .ad, .ls 0xFFFFFFFC, .an, .du, .c0, .lt, .bnz, .zp, .c0]
      (by decide +kernel) (by omega) hm ?_
    run_trace [hmask, hneg]
    refine .ret (by decide +kernel) (by omega) (by omega) hm hr ?_
    rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hbk
    exact ⟨rfl, rfl, hbk, h, .refl _ _⟩

/-- **`mm-alloc`** does what the model does. -/
theorem alloc_reaches {base : Nat} {x : UInt32} {bs : List Blk} {ds cs : List UInt32} {r : UInt32}
    {m : Nat → UInt8} (h : HeapAt m base bs)
    (hd : ds.length + 5 ≤ 256) (hcs : cs.length + 2 ≤ 256) (hr : r = 0 ∨ 256 ≤ r.toNat) :
    Reaches ⟨483, x :: ds, r :: cs, m, true⟩ fun c =>
      c.ds = answer base (allocWord x bs).1 :: ds ∧ c.cs = cs ∧ Back r c ∧
      HeapAt c.m base (allocWord x bs).2 ∧ Only (AllocIn base bs) m c.m := by
  have hm := h.code
  have h0 : toInt32 (W 0) = 0 := by decide
  by_cases hx : toInt32 x < 0
  · have hl : decide (toInt32 x < toInt32 (W 0)) = true := by simpa [h0] using hx
    have hw : allocWord x bs = (none, bs) := by simp [allocWord, MM.round, hx]
    rw [hw]
    refine .trace 490 [.du, .c0, .lt, .bnz, .zp, .c0] (by decide +kernel) (by omega) hm ?_
    run_trace [hl]
    refine .ret (by decide +kernel) (by omega) (by omega) hm hr ?_
    rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hbk
    exact ⟨rfl, rfl, hbk, h, .refl _ _⟩
  · have hv : x = W x.toNat := by simp [W]
    have hv31 : x.toNat < 2147483648 := by
      unfold toInt32 at hx; have := x.toNat_lt; simp only at hx; split at hx <;> omega
    generalize x.toNat = v at *
    subst hv
    by_cases hz : v = 0
    · subst hz
      have h01 : allocWord (W 0) bs = allocWord (W 1) bs := by
        unfold allocWord
        rw [show MM.round (toInt32 (W 0)) = MM.round (toInt32 (W 1)) by decide +kernel]
      rw [h01]
      refine .trace 498 [.du, .c0, .lt, .bz 491, .du, .c0, .eq, .bnz, .zp, .c1] (by decide +kernel)
        (by omega) hm ?_
      run_trace []
      exact round_reaches h (by omega) (by omega) hd hcs hr
    · refine .trace 498 [.du, .c0, .lt, .bz 491, .du, .c0, .eq, .bz 498] (by decide +kernel)
        (by omega) hm ?_
      run_trace [hz]
      exact round_reaches h (by omega) hv31 hd hcs hr

/-- A block at `o` lies within the heap. -/
theorem size_span : ∀ {bs : List Blk} {o k : Nat}, MM.size o bs = some k → o + 12 + k ≤ span bs
  | [], _, _, h => by simp [MM.size, Heap.sizeAt] at h
  | b :: bs, o, k, h => by
    simp only [MM.size, Heap.sizeAt] at h
    simp only [span]
    split at h
    · obtain rfl : b.size = k := by simpa using h
      omega
    · split at h
      · simp at h
      · have := size_span (bs := bs) h; omega

theorem free_nil (o : Nat) : MM.free o [] = [] := by simp [MM.free, Heap.free]

theorem free_cons (o : Nat) (b : Blk) (bs : List Blk) : MM.free o (b :: bs) =
    if o = 0 then ⟨b.size, false⟩ :: bs else b :: MM.free (o - 12 - b.size) bs := by
  simp [MM.free, Heap.free]

theorem free_span (o : Nat) : ∀ bs : List Blk, span (MM.free o bs) = span bs := by
  intro bs
  induction bs generalizing o with
  | nil => rw [free_nil]
  | cons b bs ih => rw [free_cons]; split <;> simp only [span, ih]

theorem link_free (o p : Nat) (bs : List Blk) : link p (MM.free o bs) = link p bs := by
  cases bs with
  | nil => rw [free_nil]
  | cons b bs => rw [free_cons]; split <;> rfl

/-- Clearing the mark of the block at `o` frees it. -/
theorem free_chain {m : Nat → UInt8} : ∀ {bs : List Blk} {p o k : Nat}, Chain m p bs →
    MM.size o bs = some k → Chain (writeWord m (p + o + 8) (W 0)) p (MM.free o bs)
  | [], _, _, _, _, _ => by rw [free_nil]; trivial
  | b :: bs, p, o, k, ⟨c1, c2, c3, c4⟩, h => by
    simp only [MM.size, Heap.sizeAt] at h
    rw [free_cons]
    by_cases ho : o = 0
    · subst ho
      simp only [↓reduceIte, Nat.add_zero]
      refine ⟨by rw [word_wr (by omega), c1], by rw [word_wr (by omega), c2],
        by rw [word_writeWord_self]; rfl, c4.wr _ (by omega)⟩
    · simp only [ho, ↓reduceIte] at h ⊢
      split at h
      · simp at h
      · have ih := free_chain c4 h
        rw [show p + 12 + b.size + (o - 12 - b.size) + 8 = p + o + 8 by omega] at ih
        exact ⟨by rw [word_wr (by omega), c1, link_free], by rw [word_wr (by omega), c2],
          by rw [word_wr (by omega), c3], ih⟩

/-- **`mm-free`** does what the model does. -/
theorem free_reaches {base o k : Nat} {bs : List Blk} {ds cs : List UInt32} {r : UInt32}
    {m : Nat → UInt8} (h : HeapAt m base bs) (ho : MM.size o bs = some k)
    (hd : ds.length + 3 ≤ 256) (hr : r = 0 ∨ 256 ≤ r.toNat) :
    Reaches ⟨608, W (base + o + 12) :: ds, r :: cs, m, true⟩ fun c => c.ds = ds ∧ c.cs = cs ∧
      Back r c ∧ HeapAt c.m base (MM.free o bs) ∧
      Only (fun i => base + o + 8 ≤ i ∧ i < base + o + 12) m c.m := by
  have hsp := size_span ho
  have hhi := h.hi
  have hlo := h.lo
  refine .trace 616 [.du, .bnz, .c4, .sb, .c0, .sw, .wi] (by decide +kernel) (by omega) h.code ?_
  run_trace []
  rename_i hm'
  refine .ret (by decide +kernel) (by omega) (by omega) hm' hr ?_
  rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hbk
  dsimp only at hm' ⊢
  rw [show base + o + 12 - 4 = base + o + 8 by omega] at hm' ⊢
  exact ⟨rfl, rfl, hbk, ⟨hm', hlo, by rw [free_span]; exact hhi,
    by rw [word_wr (by omega), h.start, link_free], free_chain h.chain ho⟩,
    (Only.refl _ m).wr _ fun i _ _ => ⟨by omega, by omega⟩⟩

/-- `mm-free` of `0`. -/
theorem free_zero_reaches {ds cs : List UInt32} {r : UInt32} {m : Nat → UInt8} (hm : CodeAt m)
    (hd : ds.length + 2 ≤ 256) (hr : r = 0 ∨ 256 ≤ r.toNat) :
    Reaches ⟨608, 0 :: ds, r :: cs, m, true⟩ fun c => c.ds = ds ∧ c.cs = cs ∧
      Back r c ∧ c.m = m := by
  refine .trace 618 [.du, .bz 617, .zp] (by decide +kernel) (by omega) hm ?_
  run_trace []
  refine .ret (by decide +kernel) (by omega) (by omega) hm hr ?_
  rintro ⟨ip, ds', cs', m', on⟩ rfl rfl rfl hbk
  exact ⟨rfl, rfl, hbk, rfl⟩

/-! ### On the machine -/

/-- **State `s` is a call of the routine `name`** of `mm.b4a`, with `args` on the
stack (the last on top) above `ds`, to return to `r`: an address, or `0` to halt. -/
structure Calls (s : State) (name : String) (args ds cs : List UInt32) (r : UInt32) : Prop where
  wf : WF s
  running : Running s
  ip : getIP s = MM.code.addr name
  ds : dstack s = ds ++ args
  cs : cstack s = cs ++ [r]
  ret : r = 0 ∨ 256 ≤ r.toNat

/-- **State `s'` is back from the call in `s`**: the stacks are `ds` and `cs`,
the machine is at `r` - or halted, if that is `0` - and the output and the clock
register are as they were. -/
structure Returns (s s' : State) (ds cs : List UInt32) (r : UInt32) : Prop where
  wf : WF s'
  ds : dstack s' = ds
  cs : cstack s' = cs
  back : r ≠ 0 → Running s' ∧ getIP s' = r.toNat
  halt : r = 0 → getRST s' = 0
  db : getRDB s' = 0
  ob : s'.ob = s.ob
  clk : getClk s' = getClk s

theorem Calls.returns {s : State} {name : String} {args ds cs : List UInt32} {r : UInt32}
    {ds' : List UInt32} {P : (Nat → UInt8) → Prop} (h : Calls s name args ds cs r)
    (hr : Reaches ⟨MM.code.addr name, args.reverse ++ ds.reverse, r :: cs.reverse, high s, true⟩
      fun c => c.ds = ds'.reverse ∧ c.cs = cs.reverse ∧ Back r c ∧ P c.m) :
    ∃ k, Returns s (runN k s) ds' cs r ∧ P (high (runN k s)) := by
  obtain ⟨k, c, ⟨h1, h2, ⟨h3, h4⟩, h5⟩, ha, ho, ht⟩ := hr.run s
    ⟨h.wf, h.ip, by simp [h.ds], by simp [h.cs], rfl, by simp [h.running.1], h.running.2⟩
  refine ⟨k, ⟨ha.wf, by simp [ha.ds, h1], by simp [ha.cs, h2], fun hr => ?_, fun hr => ?_, ha.db,
    ho, ht⟩, ha.m ▸ h5⟩
  · exact ⟨ha.running (by simp [h4, hr]), by rw [ha.ip, h3 hr]⟩
  · simp [ha.st, h4, hr]

/-- **`mm-init ( a bytes -- )`, proved**: with the code in memory, and an arena
after the code and within memory, it returns with the heap `MM.init bytes` at
`a`. It writes only `mm-heap` and, if there is room for it, the header. -/
theorem mm_init {s : State} {base : Nat} {x r : UInt32} {ds cs : List UInt32}
    (h : Calls s "mm-init" [W base, x] ds cs r) (hc : CodeAt (high s)) (hp : END ≤ base)
    (hs : base ≤ 65536) (hs' : base + toInt32 x ≤ 65536) (hd : ds.length + 5 ≤ 256) :
    ∃ k, Returns s (runN k s) ds cs r ∧ HeapAt (high (runN k s)) base (MM.init (toInt32 x)) ∧
      Only (fun i => (HEAP ≤ i ∧ i < HEAP + 4) ∨ (12 ≤ toInt32 x ∧ base ≤ i ∧ i < base + 12))
        (high s) (high (runN k s)) :=
  h.returns (P := fun m => HeapAt m base _ ∧ Only _ (high s) m)
    (init_reaches hc hp hs hs' (by simpa using hd) h.ret)

/-- **`mm-alloc ( n -- a )`, proved**: on a heap `bs`, it returns with the heap
that the model gives, and the address of the data of the block the model gives,
or `0`. It writes only its variables and free blocks. -/
theorem mm_alloc {s : State} {base : Nat} {bs : List Blk} {x r : UInt32} {ds cs : List UInt32}
    (h : Calls s "mm-alloc" [x] ds cs r) (hh : HeapAt (high s) base bs)
    (hd : ds.length + 5 ≤ 256) (hcs : cs.length + 2 ≤ 256) :
    ∃ k, Returns s (runN k s) (ds ++ [answer base (allocWord x bs).1]) cs r ∧
      HeapAt (high (runN k s)) base (allocWord x bs).2 ∧
      Only (AllocIn base bs) (high s) (high (runN k s)) :=
  h.returns (P := fun m => HeapAt m base _ ∧ Only _ (high s) m)
    (by
      rw [List.reverse_append]
      exact alloc_reaches hh (by simpa using hd) (by simpa using hcs) h.ret)

/-- **`mm-free ( a -- )`, proved**: for the address of the data of a block at
`o`, it returns with that block free. It writes only the mark of that block. -/
theorem mm_free {s : State} {base o k : Nat} {bs : List Blk} {r : UInt32} {ds cs : List UInt32}
    (h : Calls s "mm-free" [W (base + o + 12)] ds cs r) (hh : HeapAt (high s) base bs)
    (ho : MM.size o bs = some k) (hd : ds.length + 3 ≤ 256) :
    ∃ j, Returns s (runN j s) ds cs r ∧ HeapAt (high (runN j s)) base (MM.free o bs) ∧
      Only (fun i => base + o + 8 ≤ i ∧ i < base + o + 12) (high s) (high (runN j s)) :=
  h.returns (P := fun m => HeapAt m base _ ∧ Only _ (high s) m)
    (free_reaches hh ho (by simpa using hd) h.ret)

/-- **`mm-free` ignores `0`**: it writes nothing. -/
theorem mm_free_zero {s : State} {r : UInt32} {ds cs : List UInt32}
    (h : Calls s "mm-free" [0] ds cs r) (hc : CodeAt (high s)) (hd : ds.length + 2 ≤ 256) :
    ∃ k, Returns s (runN k s) ds cs r ∧ high (runN k s) = high s :=
  h.returns (P := fun m => m = high s) (free_zero_reaches hc (by simpa using hd) h.ret)

/-- The blocks that `MM.blocks` reads back, as the random test does, are the
blocks of the heap. -/
theorem HeapAt.blocks {s : State} {base : Nat} {bs : List Blk} (hw : WF s)
    (h : HeapAt (high s) base bs) {fuel : Nat} (hf : bs.length ≤ fuel) :
    MM.blocks s fuel (getVal s.mem (MM.code.addr "mm-heap")).toNat = bs := by
  have key : ∀ (bs : List Blk) (fuel p : Nat), bs.length ≤ fuel → END ≤ p →
      p + span bs ≤ 65536 → Chain (high s) p bs → MM.blocks s fuel (link p bs) = bs := by
    intro bs
    induction bs with
    | nil => intro fuel p _ _ _ _; cases fuel <;> simp [MM.blocks, link]
    | cons b bs ih =>
      intro fuel p hf hp hs hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      simp only [span] at hs
      simp only [List.length_cons] at hf
      have hl := link_le (p + 12 + b.size) bs
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hg : ∀ a, 256 ≤ a → a + 4 ≤ 65536 → getVal s.mem a = word (high s) a :=
          fun a h1 h2 => getVal_high s a hw h1 (by unfold MAXBYTE; omega)
        rw [link_cons, MM.blocks, ite_eq_right (by omega), hg _ (by omega) (by omega),
          hg _ (by omega) (by omega),
          hg _ (by omega) (by omega), c1, c2, c3, W_toNat (by omega), W_toNat (by omega),
          ih fuel _ (by omega) (by omega) (by omega) c4]
        obtain ⟨sz, u⟩ := b
        cases u <;> rfl
  have hlo := h.lo
  have hhi := h.hi
  have hl := link_le base bs
  rw [show MM.code.addr "mm-heap" = HEAP by decide +kernel,
    getVal_high s _ hw (by omega) (by unfold MAXBYTE; omega), h.start, W_toNat (by omega)]
  exact key bs fuel base hf hlo hhi h.chain

/-! ### Starting a call -/

/-- The state in which `B4.MM.call` runs a routine. -/
def enter (s : State) (name : String) (args : List UInt32) : State :=
  setRST (setIP (cpush (args.foldl dpush s) 0) (MM.code.addr name)) 1

theorem call_eq (s : State) (name : String) (args : List UInt32) :
    MM.call s name args = (run (enter s name args), dstack (run (enter s name args))) := rfl

theorem dpush_args : ∀ (args : List UInt32) {s : State}, WF s →
    (dstack s).length + args.length ≤ 256 →
    WF (args.foldl dpush s) ∧ dstack (args.foldl dpush s) = dstack s ++ args ∧
      Same s (args.foldl dpush s)
  | [], s, hw, _ => ⟨hw, by simp, .refl s⟩
  | a :: args, s, hw, h => by
    simp only [List.length_cons] at h
    obtain ⟨w, -, d, sm⟩ := dpush_same s a hw (dsh_lt hw (by unfold STACKSZ; omega))
    obtain ⟨w', d', sm'⟩ := dpush_args args w (by rw [d]; simp; omega)
    exact ⟨w', by simp [d', d], sm.trans sm'⟩

/-- **`B4.MM.call` makes a call**, in the sense of `Calls`, that ends with the
machine halted. -/
theorem enter_calls {s : State} {name : String} {args : List UInt32} (hw : WF s)
    (hdb : getRDB s = 0) (hd : (dstack s).length + args.length ≤ 256)
    (hc : (cstack s).length < 256) (hn : MM.code.addr name < 65536) :
    Calls (enter s name args) name args (dstack s) (cstack s) 0 ∧
      high (enter s name args) = high s := by
  obtain ⟨w1, d1, s1⟩ := dpush_args args hw hd
  obtain ⟨w2, -, d2, c2, f2⟩ := cpush_frame _ 0 w1
    (by rw [← cstack_length _ w1, s1.cs]; exact hc)
  obtain ⟨w3, i3, d3, c3, f3⟩ := setIP_frame _ (MM.code.addr name) w2 (by omega)
  unfold enter
  generalize setIP (cpush (args.foldl dpush s) 0) (MM.code.addr name) = s3 at *
  refine ⟨⟨⟨by simpa using w3.mem, w3.ds, w3.cs, by rw [getDSH_setRST]; exact w3.dsh,
    by rw [getCSH_setRST]; exact w3.csh⟩, ⟨getRST_setRST _ _ w3.mem, ?_⟩, ?_, ?_, ?_, .inl rfl⟩, ?_⟩
  · rw [getRDB_setRST, f3.db, f2.db, s1.db, hdb]
  · rw [getIP_setRST, i3]
  · rw [← d1, ← d2, ← d3]; simp [dstack]
  · rw [← s1.cs, ← c2, ← c3]; simp [cstack]
  · rw [high_setRST, f3.high, f2.high, s1.high]

/-- **The booted machine is ready**: `B4.MM.boot` holds the code, and its stacks
are empty. -/
theorem boot_ready : WF MM.boot ∧ dstack MM.boot = [] ∧ cstack MM.boot = [] ∧
    getRDB MM.boot = 0 ∧ CodeAt (high MM.boot) := by
  have hsz : mkInitialState.mem.size = MAXBYTE := by
    change (Array.replicate MAXBYTE (0 : UInt8)).size = MAXBYTE
    exact Array.size_replicate
  have hge : MM.code.writes.all (fun w => decide (256 ≤ w.1)) = true := by decide +kernel
  have h0 : ∀ a, a < 256 → mkInitialState.mem.get! a = 0 := by
    intro a ha
    change (Array.replicate MAXBYTE (0 : UInt8))[a]! = 0
    have : a < MAXBYTE := by unfold MAXBYTE; omega
    rw [getElem!_pos _ _ (by rwa [Array.size_replicate]), Array.getElem_replicate]
  have hs : (MM.code.load mkInitialState).mem.size = MAXBYTE :=
    (load_size MM.code _).trans hsz
  have hreg : ∀ off, off + 4 ≤ 256 → getVal (MM.code.load mkInitialState).mem off = 0 := by
    intro off ho
    have hb : ∀ a, a < 256 → (MM.code.load mkInitialState).mem.get! a = 0 := fun a ha =>
      (load_low MM.code _ ha hge).trans (h0 a ha)
    unfold getVal
    rw [hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega)]
    split <;> rfl
  have hdsh : getDSH MM.boot = 0 := by
    unfold MM.boot; rw [getDSH_setRST]; unfold getDSH
    rw [hreg _ (by unfold RDS_OFF; omega)]; rfl
  have hcsh : getCSH MM.boot = 0 := by
    unfold MM.boot; rw [getCSH_setRST]; unfold getCSH
    rw [hreg _ (by unfold RCS_OFF; omega)]; rfl
  refine ⟨⟨by unfold MM.boot; rw [size_setRST, hs], by unfold MM.boot; exact Array.size_replicate,
    by unfold MM.boot; exact Array.size_replicate, by omega, by omega⟩, by simp [dstack, hdsh],
    by simp [cstack, hcsh], ?_, ?_⟩
  · unfold MM.boot; rw [getRDB_setRST]; exact hreg _ (by unfold RDB_OFF; omega)
  · unfold MM.boot; rw [high_setRST]; exact (codeAt_load _ hsz).1

end Aptop.ProgramTheory.MM
