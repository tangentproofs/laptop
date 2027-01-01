import Ampheck.Replay

/-!
# What is true of every suggestion list

A check of the whole suggestion pane over the shipped laws is expensive when the
kernel evaluates the pane in one piece: every match of every law is live at once.
The theorems here are about *every* document, and are proved and not evaluated.
They let `Ampheck.Replay.Matching` and `Ampheck.Replay.Conditional` state the same
checks over the same shipped lists and evaluate much less at a time:

* `Doc.rank` always gives a list in order, and ranking it again changes nothing
  (`ranked_rank`, `Doc.rank_rank`);
* the suggestions of the laws with some names are exactly what
  `Doc.suggestionsFor` computes for those names (`Doc.filter_suggestions`);
* a suggestion with a premise comes from a match of a conditional reading
  (`Doc.reading_of_premise`), so a claim about every conditional row follows from
  one about those matches (`conditionalRows_of_open`).
-/

namespace Ampheck

/-! ### Lists -/

/-- Two lists in order, with the same elements of each key in the same order, are
the same list. -/
theorem eq_of_pairwise_of_filter {α κ} [DecidableEq κ] {le : α → α → Prop} {key : α → κ}
    (anti : ∀ a b, le a b → le b a → key a = key b) :
    ∀ {xs ys : List α}, xs.Pairwise le → ys.Pairwise le →
      (∀ k, xs.filter (fun a => key a == k) = ys.filter (fun a => key a == k)) → xs = ys
  | [], [], _, _, _ => rfl
  | x :: xs, [], _, _, h => by simpa using h (key x)
  | [], y :: ys, _, _, h => by simpa using h (key y)
  | x :: xs, y :: ys, hx, hy, h => by
      have hk : key x = key y := by
        refine Decidable.byContradiction fun hne => ?_
        have mx : x ∈ (y :: ys).filter (fun a => key a == key x) := by rw [← h]; simp
        have my : y ∈ (x :: xs).filter (fun a => key a == key y) := by rw [h]; simp
        simp only [List.mem_filter, List.mem_cons] at mx my
        have mx' : x ∈ ys := mx.1.resolve_left fun e => hne (by rw [e])
        have my' : y ∈ xs := my.1.resolve_left fun e => hne (by rw [e])
        exact hne (anti x y ((List.pairwise_cons.1 hx).1 y my')
          ((List.pairwise_cons.1 hy).1 x mx'))
      have hxy : x = y := by
        have := h (key x)
        rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp [hk])] at this
        exact (List.cons.inj this).1
      subst hxy
      congr 1
      refine eq_of_pairwise_of_filter anti (List.pairwise_cons.1 hx).2
        (List.pairwise_cons.1 hy).2 fun k => ?_
      have := h k
      by_cases e : key x = k
      · rw [List.filter_cons_of_pos (by simp [e]), List.filter_cons_of_pos (by simp [e])] at this
        exact (List.cons.inj this).2
      · rwa [List.filter_cons_of_neg (by simp [e]), List.filter_cons_of_neg (by simp [e])] at this

theorem filter_flatMap_congr {α β} {xs : List α} {f g : α → List β} {p : β → Bool}
    (h : ∀ x ∈ xs, (f x).filter p = g x) : (xs.flatMap f).filter p = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, h x (by simp),
        ih fun y hy => h y (by simp [hy])]

theorem flatMap_eq_of_mem {α β} {f : α → List β} {v : α} :
    ∀ {ks : List α}, ks.Nodup → v ∈ ks → (∀ k, k ≠ v → f k = []) → ks.flatMap f = f v
  | k :: ks, nd, mem, h => by
      rw [List.nodup_cons] at nd
      rw [List.flatMap_cons]
      rcases List.mem_cons.1 mem with rfl | mem
      · have : ks.flatMap f = [] := List.flatMap_eq_nil_iff.2 fun k' hk' =>
          h k' fun e => nd.1 (e ▸ hk')
        rw [this, List.append_nil]
      · rw [h k fun e => nd.1 (e ▸ mem), List.nil_append, flatMap_eq_of_mem nd.2 mem h]

/-! ### The stable sort -/

theorem mem_insertNat {n k : Nat} : ∀ {js : List Nat}, n ∈ insertNat k js ↔ n = k ∨ n ∈ js
  | [] => by simp [insertNat]
  | j :: js => by
      rw [insertNat]
      split
      · simp
      · rw [List.mem_cons, mem_insertNat, List.mem_cons]
        exact or_left_comm

theorem pairwise_insertNat {k : Nat} : ∀ {js : List Nat}, js.Pairwise (· < ·) → k ∉ js →
    (insertNat k js).Pairwise (· < ·)
  | [], _, _ => by simp [insertNat]
  | j :: js, h, hk => by
      have ⟨hj, hjs⟩ := List.pairwise_cons.1 h
      have hne : k ≠ j := fun e => hk (by simp [e])
      rw [insertNat]
      split
      · refine List.pairwise_cons.2 ⟨fun n hn => ?_, h⟩
        rcases List.mem_cons.1 hn with rfl | hn
        · omega
        · have := hj n hn; omega
      · refine List.pairwise_cons.2 ⟨fun n hn => ?_,
          pairwise_insertNat hjs fun m => hk (by simp [m])⟩
        rcases mem_insertNat.1 hn with rfl | hn
        · omega
        · exact hj n hn

theorem mem_sortNats {n : Nat} : ∀ {ks : List Nat}, n ∈ sortNats ks ↔ n ∈ ks
  | [] => by simp [sortNats]
  | k :: ks => by rw [sortNats, mem_insertNat, mem_sortNats, List.mem_cons]

theorem pairwise_sortNats : ∀ {ks : List Nat}, ks.Nodup → (sortNats ks).Pairwise (· < ·)
  | [], _ => by simp [sortNats]
  | k :: ks, h => by
      rw [List.nodup_cons] at h
      rw [sortNats]
      exact pairwise_insertNat (pairwise_sortNats h.2) fun m => h.1 (mem_sortNats.1 m)

private theorem dedup_foldl (xs : List Nat) : ∀ acc : List Nat, acc.Nodup →
    let r := xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) acc
    r.Nodup ∧ ∀ n, n ∈ r ↔ n ∈ acc ∨ n ∈ xs := by
  induction xs with
  | nil => intro acc h; simpa using h
  | cons x xs ih =>
      intro acc h
      rw [List.foldl_cons]
      by_cases hx : x ∈ acc
      · rw [ite_eq_left (by simpa using hx)]
        refine ⟨(ih acc h).1, fun n => ((ih acc h).2 n).trans ?_⟩
        constructor
        · rintro (m | m) <;> simp [m]
        · intro m
          rcases m with m | m
          · exact .inl m
          · rcases List.mem_cons.1 m with rfl | m
            · exact .inl hx
            · exact .inr m
      · rw [ite_eq_right (by simpa using hx)]
        have ih := ih (x :: acc) (List.nodup_cons.2 ⟨hx, h⟩)
        refine ⟨ih.1, fun n => (ih.2 n).trans ?_⟩
        simp only [List.mem_cons]
        constructor
        · rintro ((m | m) | m) <;> simp [m]
        · rintro (m | m | m) <;> simp [m]

theorem nodup_dedup (xs : List Nat) : (dedup xs).Nodup :=
  List.pairwise_reverse.2 ((dedup_foldl xs [] List.nodup_nil).1.imp fun h => Ne.symm h)

theorem mem_dedup {n : Nat} {xs : List Nat} : n ∈ dedup xs ↔ n ∈ xs := by
  rw [dedup, List.mem_reverse, (dedup_foldl xs [] List.nodup_nil).2]
  simp

/-- A sort by one more key puts that key first and keeps the order it was given
among elements of equal key. -/
def LexLe {α} (key : α → Nat) (R : α → α → Prop) (a b : α) : Prop :=
  key a < key b ∨ (key a = key b ∧ R a b)

theorem pairwise_stableBy {α} {key : α → Nat} {R : α → α → Prop} {xs : List α}
    (h : xs.Pairwise R) : (stableBy key xs).Pairwise (LexLe key R) := by
  rw [stableBy, List.pairwise_flatMap]
  refine ⟨fun k _ => ?_, (pairwise_sortNats (nodup_dedup _)).imp fun {k k'} hk a ha b hb => ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb r => ?_) (h.filter _)
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    exact .inr ⟨ha.2.trans hb.2.symm, r⟩
  · simp only [List.mem_filter, beq_iff_eq] at ha hb
    exact .inl (by omega)

/-- A stable sort leaves the elements of one key as it found them. -/
theorem filter_stableBy {α} {key : α → Nat} {q : α → Bool}
    (hq : ∀ a b, q a = true → q b = true → key a = key b) (xs : List α) :
    (stableBy key xs).filter q = xs.filter q := by
  by_cases h : ∃ a ∈ xs, q a = true
  · obtain ⟨a, ha, qa⟩ := h
    have nd : (sortNats (dedup (xs.map key))).Nodup :=
      (pairwise_sortNats (nodup_dedup _)).imp fun h => Nat.ne_of_lt h
    have mem : key a ∈ sortNats (dedup (xs.map key)) :=
      mem_sortNats.2 (mem_dedup.2 (List.mem_map_of_mem ha))
    rw [stableBy, filter_flatMap_congr (g := fun k =>
      (xs.filter fun x => key x == k).filter q) fun _ _ => rfl,
      flatMap_eq_of_mem nd mem ?_, List.filter_filter]
    · refine List.filter_congr fun b _ => ?_
      by_cases qb : q b = true
      · simp [qb, hq b a qb qa]
      · simp [qb]
    · intro k hk
      rw [List.filter_filter, List.filter_eq_nil_iff]
      intro b _ hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact hk (hb.2.symm.trans (hq b a hb.1 qa))
  · have none : ∀ a ∈ xs, ¬ q a = true := fun a ha qa => h ⟨a, ha, qa⟩
    rw [List.filter_eq_nil_iff.2 none, List.filter_eq_nil_iff]
    intro a ha
    simp only [stableBy, List.mem_flatMap, List.mem_filter] at ha
    obtain ⟨_, _, ha, _⟩ := ha
    exact none a ha

/-! ### The order of the suggestions -/

namespace Doc

/-- The numbers `Doc.rank` sorts by, most important first. -/
def rankKey (s : Suggestion) : Nat × Nat × Nat × Nat × Nat :=
  (if s.holes.isEmpty then 0 else 1, if s.premise.isNone then 0 else 1,
    s.holes.length, s.result.size, s.part.rank)

/-- The order `Doc.rank` puts suggestions in. -/
def RankLe : Suggestion → Suggestion → Prop :=
  LexLe (fun s => if s.holes.isEmpty then 0 else 1)
    (LexLe (fun s => if s.premise.isNone then 0 else 1)
      (LexLe (fun s => s.holes.length)
        (LexLe (fun s => s.result.size)
          (LexLe (fun s => s.part.rank) fun _ _ => True))))

theorem RankLe.anti (a b : Suggestion) (h : RankLe a b) (h' : RankLe b a) :
    rankKey a = rankKey b := by
  simp only [RankLe, LexLe] at h h'
  simp only [rankKey, Prod.mk.injEq]
  omega

theorem pairwise_rank (ss : List Suggestion) : (rank ss).Pairwise RankLe :=
  pairwise_stableBy (pairwise_stableBy (pairwise_stableBy (pairwise_stableBy
    (pairwise_stableBy (List.pairwise_of_forall fun _ _ => trivial)))))

theorem filter_rankKey_rank (ss : List Suggestion) (k : Nat × Nat × Nat × Nat × Nat) :
    (rank ss).filter (fun s => rankKey s == k) = ss.filter (fun s => rankKey s == k) := by
  have key : ∀ a b, (rankKey a == k) = true → (rankKey b == k) = true →
      (if a.holes.isEmpty then 0 else 1) = (if b.holes.isEmpty then 0 else 1)
        ∧ (if a.premise.isNone then 0 else 1) = (if b.premise.isNone then 0 else 1)
        ∧ a.holes.length = b.holes.length ∧ a.result.size = b.result.size
        ∧ a.part.rank = b.part.rank := fun a b ha hb => by
    have := (beq_iff_eq.1 ha).trans (beq_iff_eq.1 hb).symm
    simpa only [rankKey, Prod.mk.injEq] using this
  let q := fun s => rankKey s == k
  rw [rank, filter_stableBy (q := q) fun a b ha hb => (key a b ha hb).1,
    filter_stableBy (q := q) fun a b ha hb => (key a b ha hb).2.1,
    filter_stableBy (q := q) fun a b ha hb => (key a b ha hb).2.2.1,
    filter_stableBy (q := q) fun a b ha hb => (key a b ha hb).2.2.2.1,
    filter_stableBy (q := q) fun a b ha hb => (key a b ha hb).2.2.2.2]

/-- Ranking a ranked list changes nothing. -/
theorem rank_rank (ss : List Suggestion) : rank (rank ss) = rank ss :=
  eq_of_pairwise_of_filter RankLe.anti (pairwise_rank _) (pairwise_rank _) fun k =>
    filter_rankKey_rank (rank ss) k

/-- Ranking some of the suggestions gives them in the order that ranking all of
them does. -/
theorem filter_rank (p : Suggestion → Bool) (ss : List Suggestion) :
    (rank ss).filter p = rank (ss.filter p) := by
  refine eq_of_pairwise_of_filter RankLe.anti ((pairwise_rank _).filter _) (pairwise_rank _)
    fun k => ?_
  have comm : ∀ xs : List Suggestion, (xs.filter p).filter (fun s => rankKey s == k)
      = (xs.filter fun s => rankKey s == k).filter p := fun xs => by
    rw [List.filter_filter, List.filter_filter]
    exact List.filter_congr fun s _ => Bool.and_comm _ _
  rw [filter_rankKey_rank, comm, comm, filter_rankKey_rank]

theorem mem_of_mem_rank {s : Suggestion} {ss : List Suggestion} (h : s ∈ rank ss) : s ∈ ss := by
  have : s ∈ (rank ss).filter (fun t => rankKey t == rankKey s) := by simp [h]
  rw [filter_rankKey_rank] at this
  exact (List.mem_filter.1 this).1

end Doc

/-! ### The suggestions of some of the laws -/

private theorem dedupBy_foldl {α β} [BEq β] [LawfulBEq β] {key : α → β} {p : α → Bool}
    (hp : ∀ a b, key a = key b → p a = p b) (xs : List α) : ∀ acc : List α,
    (xs.foldl (fun acc x => if acc.any (fun y => key y == key x) then acc else x :: acc)
        acc).filter p
      = (xs.filter p).foldl
          (fun acc x => if acc.any (fun y => key y == key x) then acc else x :: acc)
          (acc.filter p) := by
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases px : p x = true
      · rw [List.filter_cons_of_pos px, List.foldl_cons]
        congr 1
        have : (acc.filter p).any (fun y => key y == key x)
            = acc.any (fun y => key y == key x) := by
          rw [List.any_filter]
          congr 1
          funext y
          by_cases e : key y = key x
          · simp [e, hp y x e, px]
          · simp [e]
        rw [this]
        split
        · rfl
        · rw [List.filter_cons_of_pos px]
      · rw [List.filter_cons_of_neg px]
        congr 1
        split
        · rfl
        · rw [List.filter_cons_of_neg px]

theorem filter_dedupBy {α β} [BEq β] [LawfulBEq β] {key : α → β} {p : α → Bool}
    (hp : ∀ a b, key a = key b → p a = p b) (xs : List α) :
    (dedupBy key xs).filter p = dedupBy key (xs.filter p) := by
  rw [dedupBy, dedupBy, List.filter_reverse, dedupBy_foldl hp]
  rfl

theorem mem_of_mem_dedupBy {α β} [BEq β] {key : α → β} {a : α} {xs : List α}
    (h : a ∈ dedupBy key xs) : a ∈ xs := by
  have : ∀ (xs acc : List α), a ∈ xs.foldl
      (fun acc x => if acc.any (fun y => key y == key x) then acc else x :: acc) acc →
      a ∈ acc ∨ a ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc h; exact .inl h
    | cons x xs ih =>
        intro acc h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | h
        · split at h
          · exact .inl h
          · rcases List.mem_cons.1 h with rfl | h
            · simp
            · exact .inl h
        · simp [h]
  rw [dedupBy, List.mem_reverse] at h
  simpa using this xs [] h

/-- A conditional reading carries a premise. -/
theorem Law.premise_of_mem_conditional {l : Law} {v : Variant} (h : v ∈ l.conditional) :
    v.premise.isSome = true := by
  unfold Law.conditional at h
  dsimp only at h
  repeat' split at h
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl <;> rfl

/-- The readings of a law are ones that need nothing and then the conditional
ones. -/
theorem Law.variants_split (l : Law) :
    ∃ us, l.variants = us ++ l.conditional ∧ ∀ v ∈ us, v.premise = none := by
  refine ⟨_, rfl, fun v h => ?_⟩
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨⟨s, i⟩, _, h⟩ | ⟨⟨s, i⟩, _, rfl | rfl⟩
  · dsimp only at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · rfl
  · rfl

/-- The conditional readings of every law come last. -/
theorem Law.conditional_last (l : Law) :
    l.variants = l.variants.filter (·.premise.isNone) ++ l.variants.filter (·.premise.isSome) := by
  obtain ⟨us, h, none⟩ := l.variants_split
  have a : us.filter (·.premise.isNone) = us :=
    List.filter_eq_self.2 fun v hv => by simp [none v hv]
  have b : us.filter (·.premise.isSome) = [] :=
    List.filter_eq_nil_iff.2 fun v hv => by simp [none v hv]
  have c : l.conditional.filter (·.premise.isNone) = [] :=
    List.filter_eq_nil_iff.2 fun v hv => by
      have := Law.premise_of_mem_conditional hv
      cases hp : v.premise <;> simp_all
  have d : l.conditional.filter (·.premise.isSome) = l.conditional :=
    List.filter_eq_self.2 fun v hv => Law.premise_of_mem_conditional hv
  rw [h, List.filter_append, List.filter_append, a, b, c, d, List.append_nil, List.nil_append]

/-- Every reading of a law carries the law's name. -/
theorem Law.law_of_mem_variants {l : Law} {v : Variant} (h : v ∈ l.variants) :
    v.law = l.displayName := by
  simp only [Law.variants, List.mem_append, List.mem_filterMap, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨⟨s, i⟩, _, h⟩ | ⟨⟨s, i⟩, _, rfl | rfl⟩) | h
  · dsimp only at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · rfl
  · rfl
  · unfold Law.conditional at h
    dsimp only at h
    repeat' split at h
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    all_goals rcases h with rfl | rfl <;> rfl

/-- A reading that carries a premise is one of the conditional ones. -/
theorem Law.mem_conditional {l : Law} {v : Variant} (h : v ∈ l.variants)
    (hp : v.premise.isSome = true) : v ∈ l.conditional := by
  obtain ⟨us, e, none⟩ := l.variants_split
  rw [e] at h
  refine (List.mem_append.1 h).resolve_left fun hu => ?_
  rw [none v hu] at hp
  cases hp

namespace Doc

/-- A law in force at a place of a level is a loaded one or a fact of the context. -/
theorem mem_lawsAt {d : Doc} {inner : List (String × Expr)} {l : Law} (h : l ∈ d.lawsAt inner) :
    l ∈ d.laws ∨ ∃ f ∈ d.stack, l ∈ f.ctx := by
  have ctx : ∀ (fs : List Frame) (acc : List String × List Law),
      l ∈ (fs.foldl (fun (names, ls) f =>
        (names ++ (d.rebindsOf f).map (·.1),
          ls ++ if names.isEmpty then f.ctx
            else f.ctx.filter fun l => d.prog.saysPast names l.stmt)) acc).2 →
      l ∈ acc.2 ∨ ∃ f ∈ fs, l ∈ f.ctx := by
    intro fs
    induction fs with
    | nil => intro acc h; exact .inl h
    | cons f fs ih =>
        intro acc h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | ⟨g, hg, h⟩
        · rcases List.mem_append.1 h with h | h
          · exact .inl h
          · refine .inr ⟨f, by simp, ?_⟩
            split at h
            · exact h
            · exact (List.mem_filter.1 h).1
        · exact .inr ⟨g, by simp [hg], h⟩
  rcases List.mem_append.1 h with h | h
  · exact .inr ((ctx _ _ h).resolve_left (by simp))
  · refine .inl ?_
    split at h
    · exact h
    · exact (List.mem_filter.1 h).1

/-- A suggestion made by a reading of a law carries that law's name. The argument
says that the suggestion is in the list the readings of the law make at one
place. -/
local macro "of_reading" h:term : tactic => `(tactic| (
  obtain ⟨v, hv, h₁⟩ := List.mem_flatMap.1 $h
  split at h₁
  · cases h₁
  · obtain ⟨σ, _, h₂⟩ := List.mem_filterMap.1 h₁
    have name := Law.law_of_mem_variants hv
    -- The reading needs nothing, or it has a premise, settled or not.
    rcases hp : v.premise with _ | q
    · simp only [hp, Option.map_none] at h₂
      repeat' split at h₂
      all_goals first
        | (simp at h₂; done)
        | (have e := Option.some.inj h₂
           subst e
           exact name)
    · simp only [hp, Option.map_some] at h₂
      repeat' split at h₂
      all_goals first
        | (simp at h₂; done)
        | (have e := Option.some.inj h₂
           subst e
           exact name)))

/-- A suggestion made by a rule carries the rule's name. -/
local macro "of_rule" h:term : tactic => `(tactic| (
  obtain ⟨r, _, h₁⟩ := List.mem_filterMap.1 $h
  split at h₁
  · split at h₁
    · cases h₁
    · cases h₁; exact ⟨rfl, rfl⟩
  · cases h₁))

/-- The suggestions of the laws and rules with some names are what
`Doc.suggestionsFor` computes for those names: the pane filtered is the pane that
never matched the other laws. -/
theorem filter_suggestions (d : Doc) (named : String → Bool) :
    d.suggestions.filter (fun s => named s.law) = d.suggestionsFor named := by
  unfold suggestions suggestionsFor
  split
  · next f line _ _ =>
    dsimp only
    rw [filter_rank, filter_dedupBy (by
      intro a b h; rw [(Prod.mk.inj h).1]), List.filter_append]
    congr 3
    · refine filter_flatMap_congr fun site _ => filter_flatMap_congr fun l _ => ?_
      rw [ite_eq_right (by simp)]
      split
      · next hn =>
        rw [List.filter_eq_nil_iff]
        intro s hs
        have : s.law = l.displayName := by
          of_reading hs
        rw [this]
        simpa using hn
      · next hn =>
        rw [List.filter_eq_self]
        intro s hs
        have : s.law = l.displayName := by
          of_reading hs
        rw [this]
        simpa using hn
    · refine filter_flatMap_congr fun site _ => filter_flatMap_congr fun rule _ => ?_
      rw [ite_eq_right (by simp)]
      split
      · next hn =>
        rw [List.filter_eq_nil_iff]
        intro s hs
        have : s.law = Prog.ruleName rule ∧ s.premise = none := by of_rule hs
        rw [this.1]
        simpa using hn
      · next hn =>
        rw [List.filter_eq_self]
        intro s hs
        have : s.law = Prog.ruleName rule ∧ s.premise = none := by of_rule hs
        rw [this.1]
        simpa using hn
  · rfl

/-- The suggestions of one law. -/
theorem filter_suggestions_eq (d : Doc) (n : String) :
    d.suggestions.filter (fun s => s.law == n) = d.suggestionsFor (· == n) :=
  d.filter_suggestions (· == n)

/-- The suggestions of one law that pass one more test. -/
theorem filter_suggestions_and (d : Doc) (n : String) (q : Suggestion → Bool) :
    d.suggestions.filter (fun s => s.law == n && q s) = (d.suggestionsFor (· == n)).filter q := by
  rw [← filter_suggestions_eq, List.filter_filter]
  exact List.filter_congr fun s _ => Bool.and_comm _ _

/-- A suggestion with a premise comes from a match of a conditional reading of a law
in force, and the law variables its premise still has are holes of it. -/
theorem reading_of_premise {d : Doc} {s : Suggestion} (h : s ∈ d.suggestions)
    (hp : s.premise.isSome = true) :
    ∃ f line site l v σ q, d.frame? = some f ∧ d.focusLine? = some line
      ∧ site ∈ sites f line.expr ∧ (l ∈ d.laws ∨ ∃ f ∈ d.stack, l ∈ f.ctx)
      ∧ v ∈ l.conditional ∧ ¬ (!site.dir.allows site.ty v.op) = true
      ∧ σ ∈ Expr.matchAll v.lhs site.expr [] ∧ v.premise = some q
      ∧ ∀ x ∈ (q.instantiate σ).mvars, x ∈ s.holes := by
  unfold suggestions suggestionsFor at h
  split at h
  · next f line hf hl =>
    dsimp only at h
    rcases List.mem_append.1 (mem_of_mem_dedupBy (mem_of_mem_rank h)) with h | h
    · obtain ⟨site, hs, h⟩ := List.mem_flatMap.1 h
      obtain ⟨l, hlaw, h⟩ := List.mem_flatMap.1 h
      rw [ite_eq_right (by simp)] at h
      obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
      split at h
      · cases h
      · next ha =>
        obtain ⟨σ, hσ, h⟩ := List.mem_filterMap.1 h
        rcases hq : v.premise with _ | q
        · simp only [hq, Option.map_none] at h
          repeat' split at h
          all_goals first
            | (simp at h; done)
            | (have e := Option.some.inj h
               subst e
               simp at hp
               done)
        · have hc := Law.mem_conditional hv (by rw [hq]; rfl)
          simp only [hq, Option.map_some] at h
          repeat' split at h
          all_goals first
            | (simp at h; done)
            | (have e := Option.some.inj h
               subst e
               first
                 | (simp at hp; done)
                 | exact ⟨f, line, site, l, v, σ, q, hf, hl, hs, mem_lawsAt hlaw, hc, ha, hσ,
                     hq, fun x hx => List.mem_eraseDups.2 (List.mem_append.2 (.inr hx))⟩)
    · obtain ⟨site, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨rule, _, h⟩ := List.mem_flatMap.1 h
      rw [ite_eq_right (by simp)] at h
      have : s.law = Prog.ruleName rule ∧ s.premise = none := by of_rule h
      simp [this.2] at hp
  · cases h

end Doc

namespace Replay

/-! ### The two checks of the whole pane -/

private theorem leKey_of_lex (a b c d e a' b' c' d' e' : Nat)
    (h : a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (c < c' ∨ c = c' ∧ (d < d' ∨ d = d' ∧
      (e < e' ∨ e = e' ∧ True))))) :
    leKey [a, b, c, d, e] [a', b', c', d', e'] = true := by
  simp only [leKey, beq_iff_eq]
  repeat' split
  all_goals first | rfl | (simp only [decide_eq_true_eq]; omega)

theorem leKey_key {a b : Suggestion} (h : Doc.RankLe a b) : leKey (key a) (key b) = true :=
  leKey_of_lex _ _ _ _ _ _ _ _ _ _ h

theorem ranked_of_pairwise : ∀ {ss : List Suggestion}, ss.Pairwise Doc.RankLe →
    ranked (ss.map key) = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: ss, h => by
      have ⟨ha, hs⟩ := List.pairwise_cons.1 h
      have ih := ranked_of_pairwise hs
      simp only [List.map_cons] at ih ⊢
      rw [ranked, leKey_key (ha b (by simp)), ih]
      rfl

/-- The keys of a ranked list never go backwards. -/
theorem ranked_rank (ss : List Suggestion) : ranked ((Doc.rank ss).map key) = true :=
  ranked_of_pairwise (Doc.pairwise_rank ss)

/-- The suggestions are a ranked list. -/
theorem suggestions_eq_rank (d : Doc) : ∃ ss, d.suggestions = Doc.rank ss := by
  unfold Doc.suggestions Doc.suggestionsFor
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], rfl⟩

/-- Every document's suggestions are in order, and ranking them again changes
nothing. -/
theorem suggestions_ranked (d : Doc) :
    (ranked (d.suggestions.map key), Doc.rank d.suggestions == d.suggestions)
      = (true, true) := by
  obtain ⟨ss, h⟩ := suggestions_eq_rank d
  rw [h, ranked_rank, Doc.rank_rank, beq_self_eq_true]

/-- Whether every match of a conditional reading, of any law in force and at any
place of the line, leaves a law variable of the premise free. It does not ask
whether the premise is settled, and makes no row. -/
def premisesStayOpen (d : Doc) : Bool :=
  match d.frame?, d.focusLine? with
  | some f, some line =>
      (Doc.sites f line.expr).all fun site =>
        (d.laws ++ d.stack.flatMap Frame.ctx).all fun l =>
          l.conditional.all fun v =>
            !site.dir.allows site.ty v.op ||
              (Expr.matchAll v.lhs site.expr []).all fun σ =>
                v.premise.all fun q => !(q.instantiate σ).mvars.isEmpty
  | _, _ => true

/-- The pane has a conditional row when the suggestions of one law have one, and
every conditional row is greyed when no match settles all of a premise's
variables. -/
theorem conditionalRows_of_open {d : Doc} {n : String}
    (some : (d.suggestionsFor (· == n)).any (·.premise.isSome) = true)
    (stay : premisesStayOpen d = true) : conditionalRows d = (true, true) := by
  simp only [conditionalRows, Prod.mk.injEq, List.all_eq_true]
  constructor
  · rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
    obtain ⟨s, hs, hp⟩ := List.any_eq_true.1 some
    rw [← Doc.filter_suggestions_eq] at hs
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨(List.mem_filter.1 hs).1, hp⟩)
  · intro s hs
    have ⟨hs, hp⟩ := List.mem_filter.1 hs
    obtain ⟨f, line, site, l, v, σ, q, hf, hl, hsite, hlaw, hv, ha, hσ, hq, holes⟩ :=
      Doc.reading_of_premise hs hp
    simp only [premisesStayOpen, hf, hl] at stay
    have mem : l ∈ d.laws ++ d.stack.flatMap Frame.ctx :=
      List.mem_append.2 (hlaw.imp_right List.mem_flatMap.2)
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 stay site hsite) l mem) v hv
    have := List.all_eq_true.1 ((Bool.or_eq_true_iff.mp this).resolve_left ha) σ hσ
    simp only [hq, Option.all_some, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ this
    rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem (holes x hx)

end Replay
end Ampheck
