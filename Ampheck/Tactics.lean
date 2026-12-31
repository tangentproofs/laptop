import Lean.Elab.Tactic.Simproc

/-!
# The tactics the translation of a calculation uses

The translation (`Ampheck.ToLean`) proves each step of a calculation from the Lean
twin of the law it names. What it needs besides the twins is small and fixed:

* the margin relations `Imp`/`Rimp` and their `Trans` instances, so the links
  of a calculation chain into one proof;
* `ampheck_ac`, which shows that two ways of writing a formula differ only by
  how an association is bracketed, the order of a symmetric operator's
  operands, or a unit — which is all that separates the place a law matched,
  as the line writes it, from the law's own left side;
* the one-point simplification `Ampheck.Calc.onePoint`, the Lean side of the
  rules that eliminate an intermediate state (`substitution law`, `one point`):
  `∃x, … ∧ x = t ∧ …` is `… ∧ t = t ∧ …`, by `Ampheck.Calc.exists_eq_elim`;
* `ampheck_rule`, which proves a rule's step with that simplification;
* `ampheck_parts`, the same for `assignment by parts`, which also drops a guard
  that both parts repeat;
* `ampheck_step`, Lean's automation, for the steps no law or rule justifies — the
  ones a calculation hints as `arithmetic` — and said to be.
-/

namespace Ampheck.Calc

/-- `a ⇒ b`, as a margin relation of a `calc` chain. -/
def Imp (a b : Prop) : Prop := a → b

/-- `a ⇐ b`, as a margin relation of a `calc` chain. -/
def Rimp (a b : Prop) : Prop := b → a

instance : Trans Imp Imp Imp := ⟨fun h g x => g (h x)⟩
instance : Trans Iff Imp Imp := ⟨fun h g x => g (h.mp x)⟩
instance : Trans Imp Iff Imp := ⟨fun h g x => g.mp (h x)⟩
instance : Trans Rimp Rimp Rimp := ⟨fun h g x => h (g x)⟩
instance : Trans Iff Rimp Rimp := ⟨fun h g x => h.mpr (g x)⟩
instance : Trans Rimp Iff Rimp := ⟨fun h g x => h (g.mpr x)⟩

instance : @Trans Int Int Int (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Int.le_trans⟩
instance : @Trans Int Int Int (· ≤ ·) (· < ·) (· < ·) := ⟨Int.lt_of_le_of_lt⟩
instance : @Trans Int Int Int (· < ·) (· ≤ ·) (· < ·) := ⟨Int.lt_of_lt_of_le⟩
instance : @Trans Int Int Int (· < ·) (· < ·) (· < ·) := ⟨Int.lt_trans⟩
instance : @Trans Int Int Int (· ≥ ·) (· ≥ ·) (· ≥ ·) := ⟨fun h g => Int.le_trans g h⟩
instance : @Trans Int Int Int (· ≥ ·) (· > ·) (· > ·) := ⟨fun h g => Int.lt_of_lt_of_le g h⟩
instance : @Trans Int Int Int (· > ·) (· ≥ ·) (· > ·) := ⟨fun h g => Int.lt_of_le_of_lt g h⟩
instance : @Trans Int Int Int (· > ·) (· > ·) (· > ·) := ⟨fun h g => Int.lt_trans g h⟩

/-- The one-point law: an existential whose body pins its variable is the body
at that value. -/
theorem exists_eq_elim {α : Sort u} {p : α → Prop} (t : α) (h : ∀ x, p x → x = t) :
    (∃ x, p x) = p t :=
  propext ⟨fun ⟨x, hx⟩ => h x hx ▸ hx, fun hp => ⟨t, hp⟩⟩

/-- `nat` is not empty. -/
theorem exists_nonneg : (∃ x : Int, 0 ≤ x) = True := eq_true ⟨0, Int.le_refl 0⟩

open Lean Meta in
/-- A proof of `x = t` from a proof `h` of `b`, when one of the conjuncts of `b`
is `x = t` or `t = x` with `t` free of `x`. -/
partial def findEq (x : Expr) (b h : Expr) : MetaM (Option (Expr × Expr)) := do
  let b ← whnfR b
  match_expr b with
  | And l r =>
      if let some res ← findEq x l (mkApp3 (mkConst ``And.left) l r h) then return some res
      findEq x r (mkApp3 (mkConst ``And.right) l r h)
  | Eq _ a c =>
      if a == x && !c.containsFVar x.fvarId! then return some (c, h)
      if c == x && !a.containsFVar x.fvarId! then return some (a, ← mkEqSymm h)
      return none
  | _ => return none

open Lean Meta Simp in
/-- `∃x, … ∧ x = t ∧ …` becomes `… ∧ t = t ∧ …`: the one-point rule, as a
simplification. -/
simproc_decl onePoint (Exists _) := fun e => do
  let_expr Exists α p := e | return .continue
  let p ← instantiateMVars p
  let .lam n ty body bi := p | return .continue
  let res? ← withLocalDecl n bi ty fun x => do
    let b := body.instantiate1 x
    withLocalDeclD `h b fun h => do
      match ← findEq x b h with
      | some (t, pf) =>
          if t.containsFVar x.fvarId! then return none
          let hl ← mkLambdaFVars #[x, h] pf
          return some (t, hl)
      | none => return none
  let some (t, hl) := res? | return .continue
  let pf ← mkAppOptM ``exists_eq_elim #[α, p, t, hl]
  return .visit { expr := (mkApp p t).headBeta, proof? := some pf }

/-! ### The twin of `arithmetic`

Two integer expressions whose polynomials are equal are equal: that is Lean's
own verified normalizer (`Lean.Grind.CommRing.Expr.denote_toPoly`), and a step
by arithmetic is proved by reflection — the two sides, read as
`Lean.Grind.CommRing.Expr`, normalize to the same polynomial by computation. A
comparison is first put in normal form (`0 ≤ p`, `p = 0`, `¬(p = 0)`) by the
lemmas below, and its polynomial compared the same way. -/

open Lean.Grind.CommRing in
/-- Equal polynomials have equal values in any commutative ring. -/
theorem ring_eq {α : Type} [Lean.Grind.CommRing α] {ctx : Lean.RArray α} (a b : Expr) (h : a.toPoly == b.toPoly) :
    a.denote ctx = b.denote ctx := by
  rw [← Expr.denote_toPoly, ← Expr.denote_toPoly, eq_of_beq h]

theorem ge_norm (a b : Int) : (a ≥ b) = (0 ≤ a - b - 0) := by apply propext; omega
theorem le_norm (a b : Int) : (a ≤ b) = (0 ≤ b - a - 0) := by apply propext; omega
theorem gt_norm (a b : Int) : (a > b) = (0 ≤ a - b - 1) := by apply propext; omega
theorem lt_norm (a b : Int) : (a < b) = (0 ≤ b - a - 1) := by apply propext; omega
theorem eq_norm (a b : Int) : (a = b) = (a - b - 0 = 0) := by apply propext; omega
theorem ne_norm (a b : Int) : (a ≠ b) = ¬(a - b - 0 = 0) := by apply propext; omega
theorem eq_zero_neg (p q : Int) (h : p = -q) : (p = 0) = (q = 0) := by apply propext; omega
theorem ne_zero_neg (p q : Int) (h : p = -q) : (¬(p = 0)) = ¬(q = 0) := by apply propext; omega

namespace Rational

theorem ge_norm (a b : Rat) : (a ≥ b) = (0 ≤ a - b) := by
  apply propext; simpa using Rat.le_iff_sub_nonneg b a
theorem le_norm (a b : Rat) : (a ≤ b) = (0 ≤ b - a) := by
  apply propext; simpa using Rat.le_iff_sub_nonneg a b
theorem gt_norm (a b : Rat) : (a > b) = (0 < a - b) := by
  apply propext; simpa using Rat.lt_iff_sub_pos b a
theorem lt_norm (a b : Rat) : (a < b) = (0 < b - a) := by
  apply propext; simpa using Rat.lt_iff_sub_pos a b
theorem eq_norm (a b : Rat) : (a = b) = (a - b = 0) := by grind
theorem ne_norm (a b : Rat) : (a ≠ b) = ¬(a - b = 0) := by grind
theorem eq_zero_neg (p q : Rat) (h : p = -q) : (p = 0) = (q = 0) := by grind
theorem ne_zero_neg (p q : Rat) (h : p = -q) : (¬(p = 0)) = ¬(q = 0) := by grind

/-- The fixed algebra used to certify denominator clearing. -/
theorem atom (a : Rat) : a = a / (1 : Rat) := by grind
theorem zero (a : Rat) : a / (0 : Rat) = 0 / (1 : Rat) := by grind
theorem div (a n : Rat) (d k : Nat) (h : a = n / (d : Rat)) :
    a / (k : Rat) = n / ((d * k : Nat) : Rat) := by
  simp only [Rat.natCast_mul]; grind
theorem add (a b n m : Rat) (d e : Nat)
    (hd : (d : Rat) ≠ 0) (he : (e : Rat) ≠ 0)
    (ha : a = n / (d : Rat)) (hb : b = m / (e : Rat)) :
    a + b = (n * (e : Rat) + m * (d : Rat)) / ((d * e : Nat) : Rat) := by
  simp only [Rat.natCast_mul]; grind
theorem sub (a b n m : Rat) (d e : Nat)
    (hd : (d : Rat) ≠ 0) (he : (e : Rat) ≠ 0)
    (ha : a = n / (d : Rat)) (hb : b = m / (e : Rat)) :
    a - b = (n * (e : Rat) - m * (d : Rat)) / ((d * e : Nat) : Rat) := by
  simp only [Rat.natCast_mul]; grind
theorem mul (a b n m : Rat) (d e : Nat)
    (ha : a = n / (d : Rat)) (hb : b = m / (e : Rat)) :
    a * b = (n * m) / ((d * e : Nat) : Rat) := by
  simp only [Rat.natCast_mul]; grind
theorem eq (a b n m : Rat) (d e : Nat)
    (hd : (d : Rat) ≠ 0) (he : (e : Rat) ≠ 0)
    (ha : a = n / (d : Rat)) (hb : b = m / (e : Rat))
    (h : n * (e : Rat) = m * (d : Rat)) : a = b := by grind

end Rational

/-! ### Powers, halves and logarithms

What the twins of `laws/power.laws` need beyond automation. A power's exponent is
an `Int` that is read as a natural number, `x ^ y.toNat`, and `log y` is
`Nat.log2 y.toNat`. -/

theorem pow_zero (x : Int) : x ^ Int.toNat 0 = 1 := by simp

theorem pow_pred (x y : Int) (h : y > 0) :
    x * x ^ (y - 1).toNat = x ^ y.toNat := by
  have e : y.toNat = (y - 1).toNat + 1 := by omega
  rw [e, Int.pow_succ, Int.mul_comm]

theorem pow_half (x y : Int) (h : y % 2 = 0) :
    (x * x) ^ (y / 2).toNat = x ^ y.toNat := by
  have e : y.toNat = 2 * (y / 2).toNat := by omega
  rw [e, Int.pow_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem rat_pow_zero (x : Rat) : x ^ Int.toNat 0 = 1 := Rat.pow_zero x

theorem rat_pow_pred (x : Rat) (y : Int) (h : y > 0) :
    x * x ^ (y - 1).toNat = x ^ y.toNat := by
  have e : y.toNat = (y - 1).toNat + 1 := by omega
  rw [e, Rat.pow_succ, Rat.mul_comm]

theorem rat_pow_half (x : Rat) (y : Int) (h : y % 2 = 0) :
    (x * x) ^ (y / 2).toNat = x ^ y.toNat := by
  have e : y.toNat = 2 * (y / 2).toNat := by omega
  rw [e]
  have hpow : ∀ n : Nat, (x * x) ^ n = x ^ (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [Nat.mul_succ, Nat.add_succ, Nat.add_zero, Rat.pow_succ, ih, Rat.mul_assoc]
  exact hpow _

theorem log2_mono {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hn : n ≠ 0 := by omega
    exact (Nat.le_log2 hn).2 (Nat.le_trans (Nat.log2_self_le hm) h)

theorem log_half (y : Int) (h : y % 2 = 0 ∧ y > 0) :
    (((y / 2).toNat.log2 : Nat) : Int) + 1 = ((y.toNat.log2 : Nat) : Int) := by
  have e : (y / 2).toNat = y.toNat / 2 := by omega
  have h2 : 2 ≤ y.toNat := by omega
  rw [e, Nat.log2_def y.toNat, ite_eq_left h2]
  omega

theorem log_mono (a b y : Int) (h : a ≤ b + (((y - 1).toNat.log2 : Nat) : Int)) :
    a ≤ b + ((y.toNat.log2 : Nat) : Int) := by
  have := log2_mono (show (y - 1).toNat ≤ y.toNat by omega)
  omega

theorem rat_log_mono (a b : Rat) (y : Int)
    (h : a ≤ b + (((y - 1).toNat.log2 : Nat) : Int)) :
    a ≤ b + ((y.toNat.log2 : Nat) : Int) := by
  have h1 := log2_mono (show (y - 1).toNat ≤ y.toNat by omega)
  have h2 := Rat.intCast_le_intCast.mpr (Int.ofNat_le.mpr h1)
  exact Rat.le_trans h (Rat.add_le_add_left.mpr h2)

theorem rat_log_bound (a b : Rat) (y : Int)
    (h : (y = 0 → a = b) ∧ (¬y = 0 → a ≤ b + ((y.toNat.log2 : Nat) : Int))) :
    a ≤ b + ((y.toNat.log2 : Nat) : Int) := by
  by_cases hy : y = 0
  · have h0 : ((y.toNat.log2 : Nat) : Int) = 0 := by subst hy; simp
    rw [h0, h.1 hy, Rat.intCast_zero, Rat.add_zero]
    exact Rat.le_refl
  · exact h.2 hy

theorem rat_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem rat_intCast_ite (c : Prop) [Decidable c] (a b : Int) :
    (((if c then a else b) : Int) : Rat) = if c then (a : Rat) else (b : Rat) := by
  split <;> rfl

instance : Trans (α := Rat) (β := Rat) (γ := Rat) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Rat.le_trans⟩
instance : Trans (α := Rat) (β := Rat) (γ := Rat) (· < ·) (· ≤ ·) (· < ·) :=
  ⟨fun h k => by grind⟩
instance : Trans (α := Rat) (β := Rat) (γ := Rat) (· ≤ ·) (· < ·) (· < ·) :=
  ⟨fun h k => by grind⟩
instance : Trans (α := Rat) (β := Rat) (γ := Rat) (· < ·) (· < ·) (· < ·) :=
  ⟨fun h k => by grind⟩

theorem rat_add_left_comm (a b c : Rat) : a + (b + c) = b + (a + c) := by
  rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc]

theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

/-! ### Congruence that gains the negation of the other side -/

theorem or_congr_right_of_not {a b c : Prop} (h : ¬a → (b ↔ c)) : (a ∨ b) ↔ (a ∨ c) := by
  by_cases ha : a <;> simp [ha]; exact h ha

theorem or_congr_left_of_not {a b c : Prop} (h : ¬c → (a ↔ b)) : (a ∨ c) ↔ (b ∨ c) := by
  by_cases hc : c <;> simp [hc]; exact h hc

theorem imp_congr_left_of_not {a b c : Prop} (h : ¬c → (a ↔ b)) : (a → c) ↔ (b → c) := by
  by_cases hc : c
  · simp [hc]
  · rw [h hc]

end Ampheck.Calc

/-- Prove the twin of a law of powers or logarithms. -/
macro "ampheck_power" : tactic =>
  `(tactic| first
    | exact Ampheck.Calc.rat_pow_zero _
    | exact Ampheck.Calc.rat_pow_pred _ _ (by assumption)
    | exact Ampheck.Calc.rat_pow_half _ _ (by assumption)
    | exact Ampheck.Calc.rat_log_mono _ _ _ (by assumption)
    | exact Ampheck.Calc.rat_log_bound _ _ _ (by assumption)
    | exact Ampheck.Calc.pow_zero _
    | exact Ampheck.Calc.pow_pred _ _ (by assumption)
    | exact Ampheck.Calc.pow_half _ _ (by assumption)
    | exact Ampheck.Calc.log_half _ (by assumption)
    | exact Ampheck.Calc.log_mono _ _ _ (by assumption))

/-- Prove that two formulas differ only by where integers are lifted to rationals: a
comparison of integers is that of the lifted sides, and lifting goes through sums,
products, powers and `if`. -/
macro "ampheck_cast" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [ge_iff_le, gt_iff_lt, ne_eq, ← Rat.intCast_le_intCast, ← Rat.intCast_lt_intCast,
        ← Rat.intCast_inj, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg,
        Rat.intCast_pow, Rat.intCast_zero, Rat.intCast_one, Rat.intCast_ofNat,
        Ampheck.Calc.rat_intCast_ite]; done))

/-- Prove that two formulas differ only by association, symmetry and units. -/
macro "ampheck_ac" : tactic =>
  `(tactic| first
    | rfl
    | exact Iff.rfl
    | ac_rfl
    | (simp (config := { maxSteps := 4000 }) only [and_assoc, and_comm, and_left_comm, or_assoc, or_comm, or_left_comm,
        and_true, true_and, or_false, false_or, eq_comm, ne_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
        Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_zero, Int.zero_add,
        Int.mul_one, Int.one_mul, Rat.add_assoc, Rat.add_comm, Ampheck.Calc.rat_add_left_comm,
        Rat.mul_assoc, Rat.mul_comm, Ampheck.Calc.rat_mul_left_comm, Rat.add_zero, Rat.zero_add,
        Rat.mul_one, Rat.one_mul]; done)
    | ampheck_cast)

/-- Prove a rule's step: eliminate the intermediate states the step pins, by the
one-point rule, and the ones nothing mentions. -/
macro "ampheck_rule" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [and_assoc, Ampheck.Calc.onePoint, exists_const, eq_self_iff_true, true_and,
        and_true, exists_and_left, exists_and_right, Ampheck.Calc.exists_nonneg]; done)
    | ((simp only [and_assoc, Ampheck.Calc.onePoint, exists_const, eq_self_iff_true, true_and,
        and_true, exists_and_left, exists_and_right, Ampheck.Calc.exists_nonneg]) <;>
       -- What is left of a guard over `nat` is the theorem's own hypothesis
       -- that the variable is at least zero, a numeral, or a sum or product of
       -- those.
       (first
         | ampheck_ac
         | (simp only [*, and_true, true_and, Int.reduceLE, Int.le_refl, Int.add_nonneg,
             Int.mul_nonneg, Int.ediv_nonneg, Int.natCast_nonneg]; done)
         | ((simp only [*, and_true, true_and, Int.reduceLE, Int.le_refl, Int.add_nonneg,
             Int.mul_nonneg, Int.ediv_nonneg, Int.natCast_nonneg]) <;> ampheck_ac))))

/-- Prove a step of assignment by parts: eliminate the intermediate states, which
the assignments pin, on both sides. What is left is one conjunction, with the
guards of the state over `nat` written once on one side and twice on the other. -/
macro "ampheck_parts" : tactic =>
  `(tactic| (simp only [and_assoc, Ampheck.Calc.onePoint, eq_self_iff_true, true_and, and_true,
      and_comm, and_left_comm, and_self, and_self_left]; done))

/-- Prove one link of a translated calculation by Lean's automation: for the
steps no law or rule justifies. -/
macro "ampheck_step" : tactic =>
  `(tactic| ((try simp only [Ampheck.Calc.Imp, Ampheck.Calc.Rimp]) <;>
             first
               | grind
               | (simp <;> grind)
               | omega
               | (simp only [and_assoc, exists_and_left, exists_and_right, exists_eq_left,
                    exists_eq_right, exists_const, Ampheck.Calc.onePoint] <;>
                  first | grind | (simp <;> grind) | omega)
               | ((repeat' (first | apply exists_congr | apply forall_congr' | intro))
                    <;> first | grind | (simp <;> grind) | omega)))

/-- Prove a premise of a conditional law that no fact of the context states: that
a `nat` expression is at least zero, from the theorem's own hypotheses. -/
macro "ampheck_premise" : tactic =>
  `(tactic| first
    | assumption
    | (simp only [*, Int.add_nonneg, Int.mul_nonneg, Int.ediv_nonneg, Int.natCast_nonneg,
        Int.reduceLE, Int.le_refl]; done)
    | ampheck_step)
