import Aptop.ProgramTheory.CompileNet
import Aptop.ProgramTheory.NetworkLang
import Aptop.ProgramTheory.CompileBT
import Aptop.ProgramTheory.CompileProb
import Aptop.ProgramTheory.CompileFault

/-!
# Running the language on b4 (`interp --b4`)

The part of the language the b4 compiler takes — `ok`, `tick`, `x:= e`, `if`,
`while`, `do`/`exit` loops, `for` loops, `new x := e in P end`, simultaneous
assignment, specifications with parameters and recursion, `c! e`, `c?`, and a
`||` of processes as the whole program — read by the language's own parser,
which builds the compiler's statements (`CompileB4.Stmt`) beside each program it
reads (`parseToksShadow`), compiled, and run: a single program on one b4
machine, a network on a swarm (`B4.Swarm`). Named statements are laid out from
`0x100` and called with `cl`; local variables keep their old values on the
control stack. `≠ ≤ > ≥` are rewritten into `= <` and `¬`, `⇒` into `¬` and
`∨`, `a ^ n` (for a literal `n`) into products, and `div`/`mod` by a divisor
that may be negative into a conditional expression, and `floor (log a)` into a sum
of comparisons with the powers of two, all of which the compiler
handles. What the machine computes is, by `CompileB4.load_correct` and
`CompileNet.swarm_correct`, what the language computes, as long as no value
leaves 32 bits; `interp --selftest` also compares the two on the demonstrations.
-/

namespace Aptop.ProgramTheory.Interpreter.Lang

open Aptop.ProgramTheory.Interpreter.Demo (Tok Toks)
open Aptop.ProgramTheory.CompileB4 Aptop.ProgramTheory.CompileNet B4

/-- `1 × a × ⋯ × a`, with `n` factors `a`. -/
def Exp.powB4 (a : Exp) : ℕ → Exp
  | 0 => .lit (.int 1)
  | n + 1 => .bin .mul (a.powB4 n) a

/-- `a div b` and `a mod b` by the machine's `dv` and `md`, which agree with the
book's floor division only for a positive divisor: for a negative one,
`a div b = (-a) div (-b)` and `a mod b = -((-a) mod (-b))`. -/
def Exp.divB4 (op : BinOp) (a b : Exp) : Exp :=
  let neg := fun e : Exp => Exp.un .neg e
  let byNeg := fun a b => if op = .div then .bin .div (neg a) (neg b) else neg (.bin .mod (neg a) (neg b))
  match b with
  | .lit (.int k) => if 0 < k then .bin op a b else byNeg a b
  | _ => .cond (.bin .lt b (.lit (.int 0))) (byNeg a b) (.bin op a b)

/-- `floor (log a)` for a 32-bit integer `a`: how many of `2^1, ..., 2^n` are at
most `a`, with `n = 30`, as `2^31` is not a 32-bit integer. -/
def Exp.floorLogB4 (a : Exp) : ℕ → Exp
  | 0 => .lit (.int 0)
  | n + 1 => .bin .add (a.floorLogB4 n)
      (.cond (.bin .lt a (.lit (.int (2 ^ (n + 1))))) (.lit (.int 0)) (.lit (.int 1)))

/-- An expression in the operators the compiler takes, or why not. -/
def Exp.toB4 : Exp → Except String Exp
  | .lit (.int k) => .ok (.lit (.int k))
  | .lit (.bool b) => .ok (.lit (.bool b))
  | .lit (.real x) => .ok (.lit (.real x))
  | .var x => .ok (.var x)
  | .un .neg (.lit (.int k)) => .ok (.lit (.int (-k)))
  | .un .neg a => do .ok (.un .neg (← a.toB4))
  | .un .not a => do .ok (.un .not (← a.toB4))
  -- both are rewritten in `B4Program.prepare`, once it is known what is a real
  | .un .floor a => do .ok (.un .floor (← a.toB4))
  | .un .floorLog a => do .ok (.un .floorLog (← a.toB4))
  | .un .log _ => .error "the b4 compiler takes log only as floor (log e): b4 has no logarithm"
  | .bin op a b => do
    let a ← a.toB4
    let b ← b.toB4
    match op with
    | .add | .sub | .mul | .eq | .lt | .and | .or | .rdiv | .radd | .rsub | .rmul | .rlt =>
      .ok (.bin op a b)
    | .div | .mod => .ok (Exp.divB4 op a b)
    | .ne => .ok (.un .not (.bin .eq a b))
    | .le => .ok (.un .not (.bin .lt b a))
    | .gt => .ok (.bin .lt b a)
    | .ge => .ok (.un .not (.bin .lt a b))
    | .imp => .ok (.bin .or (.un .not a) b)
    -- the parser makes `rdiv` for b4 (`PS.float`)
    | .qdiv => .error "b4 has no exact division"
    | .pow =>
      match b with
      | .lit (.int n) =>
        if n < 0 then .ok (.lit (.int 0))
        else if n ≤ 31 then .ok (a.powB4 n.toNat)
        else .error "the b4 compiler takes a ^ n only for a literal n up to 31"
      | _ => .error "the b4 compiler takes a ^ n only for a literal n up to 31"
  | .index (.var x) i => do .ok (.index (.var x) (← i.toB4))
  | .cond c a b => do .ok (.cond (← c.toB4) (← a.toB4) (← b.toB4))
  | .un .len (.var x) => .ok (.un .len (.var x))
  -- a two-dimensional array, laid out by rows in `B4Program.prepare`
  | .index (.index (.var x) i) j => do .ok (.index (.index (.var x) (← i.toB4)) (← j.toB4))
  | .un .len (.index (.var x) i) => do .ok (.un .len (.index (.var x) (← i.toB4)))
  | _ => .error "the b4 compiler takes only integers, binaries, variables and items of arrays"

/-- An item of a list literal: an expression, or a row of a two-dimensional one. -/
def Exp.toB4Item (e : Exp) : Except String Exp :=
  match e.items? with
  | some rs => do .ok (Exp.ofList (← rs.mapM Exp.toB4))
  | none => e.toB4

/-- Whether a statement makes a probabilistic choice. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.hasProb : Stmt → Bool
  | .prob _ _ _ _ => true
  | .seq p q | .cond _ p q | .choice p q => p.hasProb || q.hasProb
  | .loop _ p | .scope _ _ p => p.hasProb
  | _ => false

/-- A statement's expressions in the operators the compiler takes, or why not. A
list literal assigned to a variable fills it as an array. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.toB4 : Stmt → Except String Stmt
  | .assign x e => do
    match e.items? with
    | some es => .ok (.fill x (← es.mapM Exp.toB4Item))
    | none => .ok (.assign x (← e.toB4))
  | .seq p q => do .ok (.seq (← p.toB4) (← q.toB4))
  | .cond c p q => do .ok (.cond (← c.toB4) (← p.toB4) (← q.toB4))
  | .loop c p => do .ok (.loop (← c.toB4) (← p.toB4))
  | .send ch e => do .ok (.send ch (← e.toB4))
  | .scope x e p => do .ok (.scope x (← e.toB4) (← p.toB4))
  | .store x i e => do
    match i.items? with
    | some is => .ok (.store x (Exp.ofList (← is.mapM Exp.toB4)) (← e.toB4))
    | none => .ok (.store x (← i.toB4) (← e.toB4))
  | .choice p q => do .ok (.choice (← p.toB4) (← q.toB4))
  | .ensure c => do .ok (.ensure (← c.toB4))
  | .fill x es => do .ok (.fill x (← es.mapM Exp.toB4Item))
  | .prob a b p q => do .ok (.prob (← a.toB4) (← b.toB4) (← p.toB4) (← q.toB4))
  | s => .ok s

/-! ### The rewrites keep the meaning -/

theorem powB4_eval (a : Exp) (st : St) : ∀ n : ℕ,
    (a.powB4 n).eval st = BinOp.apply .pow (a.eval st) (.int n)
  | 0 => by simp [Exp.powB4, Exp.eval, BinOp.apply]
  | n + 1 => by
    simp only [Exp.powB4, Exp.eval, powB4_eval a st n]
    cases hv : a.eval st with
    | real x =>
      cases n with
      | zero => simp [BinOp.apply, Real32.pow, Value.toReal, Real32.ofInt]
      | succ n =>
        have h1 : ((n : ℤ) + 1 + 1).toNat = n + 1 + 1 := by omega
        simp [BinOp.apply, Real32.pow, Value.toReal, h1, show (0 : ℤ) < (n : ℤ) + 1 + 1 by omega]
    | int k => simp [BinOp.apply, pow_succ]; omega
    | bool b => simp [BinOp.apply, Value.toInt]
    | list l => simp [BinOp.apply, Value.toInt]
    | rat q =>
      cases n with
      | zero => simp [BinOp.apply]
      | succ n =>
        have h1 : ((n : ℤ) + 1 + 1).toNat = n + 1 + 1 := by omega
        simp [BinOp.apply, h1, pow_succ, show (0 : ℤ) < (n : ℤ) + 1 by omega,
          show (0 : ℤ) < (n : ℤ) + 1 + 1 by omega, show ((n : ℤ) + 1).toNat = n + 1 by omega]

theorem floorLogB4_count (a : Exp) (st : St) {k : ℤ} (ha : a.eval st = .int k) : ∀ n : ℕ,
    (a.floorLogB4 n).eval st = .int (min n (Nat.log 2 k.toNat) : ℕ)
  | 0 => by simp [Exp.floorLogB4, Exp.eval]
  | n + 1 => by
    have key : k < 2 ^ (n + 1) ↔ Nat.log 2 k.toNat < n + 1 := by
      have hp : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 ^ (n + 1) := by push_cast; rfl
      have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
      by_cases h0 : k.toNat = 0
      · simp only [h0, Nat.log_zero_right]; omega
      · rw [Nat.log_lt_iff_lt_pow (by norm_num) h0]; omega
    have hc : (Exp.cond (.bin .lt a (.lit (.int (2 ^ (n + 1))))) (.lit (.int 0)) (.lit (.int 1))).eval st =
        .int (if Nat.log 2 k.toNat < n + 1 then 0 else 1) := by
      simp only [Exp.eval, ha, BinOp.apply, Value.ltB_int, Value.toBool_bool, decide_eq_true_eq, key]
      split_ifs <;> rfl
    have hs : ∀ x y : ℤ, BinOp.apply .add (.int x) (.int y) = .int (x + y) := fun _ _ => rfl
    show BinOp.apply .add ((a.floorLogB4 n).eval st) (Exp.eval _ st) = _
    rw [floorLogB4_count a st ha n, hc, hs]
    congr 1
    split_ifs with h <;> omega

/-- **`floor (log a)` on b4**: for a 32-bit integer the sum of comparisons is the
exact floor of the binary logarithm. -/
theorem floorLogB4_eval (a : Exp) (st : St) {k : ℤ} (ha : a.eval st = .int k) (hk : InRange k) :
    (a.floorLogB4 30).eval st = (Exp.un .floorLog a).eval st := by
  have h : Nat.log 2 k.toNat ≤ 30 := by
    by_cases h0 : k.toNat = 0
    · simp [h0]
    · have := (Nat.log_lt_iff_lt_pow (b := 2) (x := 31) (by norm_num) h0).mpr (by have := hk.2; omega)
      omega
  rw [floorLogB4_count a st ha 30, min_eq_right h]
  simp [Exp.eval, ha, UnOp.apply, Value.floorLog_int]

theorem divB4_eval (op : BinOp) (hop : op = .div ∨ op = .mod) (a b : Exp) (st : St) :
    (Exp.divB4 op a b).eval st = BinOp.apply op (a.eval st) (b.eval st) := by
  have hneg : ∀ v : Value, (UnOp.apply .neg v).toInt = - v.toInt := by
    intro v; cases v <;> simp [UnOp.apply, Value.toInt, Value.isReal]
  have hneg' : ∀ v : Value, (UnOp.apply .neg v).wholeInt = - v.wholeInt := by
    intro v
    cases v with
    | real x =>
      simp only [UnOp.apply, Value.isReal_real, ite_true, Value.toReal, Value.wholeInt, Real32.whole?_neg]
      cases Real32.whole? x <;> simp
    | _ => simp [UnOp.apply, Value.wholeInt, Value.toInt]
  have hdiv : (Exp.bin .div (.un .neg a) (.un .neg b)).eval st = BinOp.apply .div (a.eval st) (b.eval st) := by
    simp [Exp.eval, BinOp.apply, hneg]
  have hmod : (Exp.un .neg (.bin .mod (.un .neg a) (.un .neg b))).eval st =
      BinOp.apply .mod (a.eval st) (b.eval st) := by
    have hm : ∀ x y, BinOp.apply .mod x y = .int (x.wholeInt.fmod y.wholeInt) := fun _ _ => rfl
    simp only [Exp.eval, hm, hneg', Int.neg_fmod_neg]
    simp [UnOp.apply]
  have hc : ∀ (c x : Exp) (v : Value), x.eval st = v → (Exp.cond c x x).eval st = v := by
    intro c x v h; simp [Exp.eval, h]
  have hc' : ∀ (c x y : Exp) (v : Value), x.eval st = v → y.eval st = v → (Exp.cond c x y).eval st = v := by
    intro c x y v h₁ h₂; simp only [Exp.eval]; split <;> assumption
  rcases hop with rfl | rfl
  · cases b with
    | lit v =>
      cases v with
      | int k => simp only [Exp.divB4, ite_true]; split_ifs <;> simp_all [Exp.eval]
      | _ => exact hc' _ _ _ _ hdiv rfl
    | _ => exact hc' _ _ _ _ hdiv rfl
  · cases b with
    | lit v =>
      cases v with
      | int k => simp only [Exp.divB4]; split_ifs <;> simp_all [Exp.eval]
      | _ => exact hc' _ _ _ _ hmod rfl
    | _ => exact hc' _ _ _ _ hmod rfl


/-- **The rewrites keep the value**: what `toB4` makes of an expression has the
same value as it, in every state. -/
theorem Exp.toB4_eval : ∀ (e e' : Exp), e.toB4 = .ok e' → ∀ st, e'.eval st = e.eval st := by
  intro e
  induction e using Exp.toB4.induct with
  | case1 k => intro e' h st; simp [Exp.toB4] at h; subst h; rfl
  | case2 b => intro e' h st; simp [Exp.toB4] at h; subst h; rfl
  | case3 x => intro e' h st; simp [Exp.toB4] at h; subst h; rfl
  | case4 x => intro e' h st; simp [Exp.toB4] at h; subst h; rfl
  | case5 k => intro e' h st; simp [Exp.toB4] at h; subst h; simp [Exp.eval, UnOp.apply]
  | case6 a hne ih =>
    intro e' h st
    rw [Exp.toB4] at h
    · cases ha : a.toB4 with
      | error => simp [ha, bind, Except.bind] at h
      | ok a' => simp [ha, bind, Except.bind, pure, Except.pure] at h; subst h; simp [Exp.eval, ih a' ha st]
    · exact hne
  | case7 a ih =>
    intro e' h st
    cases ha : a.toB4 with
    | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, ha] at h
    | ok a' => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, ha] at h; subst h; simp [Exp.eval, ih a' ha st]
  | case8 a ih | case9 a ih =>
    intro e' h st
    cases ha : a.toB4 with
    | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, ha] at h
    | ok a' => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, ha] at h; subst h; simp [Exp.eval, ih a' ha st]
  | case10 a => intro e' h st; simp [Exp.toB4] at h
  | case11 op a b iha ihb =>
    intro e' h st
    cases ha : a.toB4 with
    | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, ha] at h
    | ok a' =>
      cases hb : b.toB4 with
      | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, ha, hb] at h
      | ok b' =>
        have ea := iha a' ha st; have eb := ihb b' hb st
        simp only [Exp.toB4, ha, hb, bind, Except.bind] at h
        cases op <;> simp only [Except.ok.injEq, reduceCtorEq] at h
        case div => subst h; rw [divB4_eval _ (.inl rfl)]; simp [Exp.eval, ea, eb]
        case mod => subst h; rw [divB4_eval _ (.inr rfl)]; simp [Exp.eval, ea, eb]
        case ne => subst h; simp [Exp.eval, ea, eb, UnOp.apply, BinOp.apply]
        case le =>
          subst h; simp only [Exp.eval, ea, eb, UnOp.apply, BinOp.apply, Value.toBool_bool]
        case gt =>
          subst h; simp only [Exp.eval, ea, eb, BinOp.apply]
        case ge =>
          subst h; simp only [Exp.eval, ea, eb, UnOp.apply, BinOp.apply, Value.toBool_bool]
        case imp => subst h; simp [Exp.eval, ea, eb, UnOp.apply, BinOp.apply]
        case pow =>
          split at h
          · rename_i n
            have hbn : b.eval st = .int n := by rw [← eb]; rfl
            split_ifs at h with h1 h2
            · simp only [Except.ok.injEq] at h; subst h
              simp [Exp.eval, hbn, BinOp.apply, h1, show ¬ (0 ≤ n) by omega, show ¬ (0 < n) by omega]
            · simp only [Except.ok.injEq] at h; subst h
              rw [powB4_eval, ea, show ((n.toNat : ℕ) : ℤ) = n by omega]
              simp only [Exp.eval, hbn]
          · cases h
        all_goals (subst h; simp only [Exp.eval, ea, eb])
  | case12 x i ih =>
    intro e' h st
    cases hi : i.toB4 with
    | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hi] at h
    | ok i' => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hi] at h; subst h; simp [Exp.eval, ih i' hi st]
  | case13 c a b ihc iha ihb =>
    intro e' h st
    cases hc : c.toB4 with
    | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hc] at h
    | ok c' =>
      cases ha : a.toB4 with
      | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hc, ha] at h
      | ok a' =>
        cases hb : b.toB4 with
        | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hc, ha, hb] at h
        | ok b' =>
          simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hc, ha, hb] at h; subst h
          simp [Exp.eval, ihc c' hc st, iha a' ha st, ihb b' hb st]
  | case14 x => intro e' h st; simp [Exp.toB4] at h; subst h; rfl
  | case15 x i j ihi ihj =>
    intro e' h st
    cases hi : i.toB4 with
    | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hi] at h
    | ok i' =>
      cases hj : j.toB4 with
      | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hi, hj] at h
      | ok j' => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hi, hj] at h; subst h; simp [Exp.eval, ihi i' hi st, ihj j' hj st]
  | case16 x i ih =>
    intro e' h st
    cases hi : i.toB4 with
    | error => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hi] at h
    | ok i' => simp [Exp.toB4, bind, Except.bind, pure, Except.pure, hi] at h; subst h; simp [Exp.eval, ih i' hi st]
  | case17 =>
    intro e' h st
    unfold Exp.toB4 at h
    split at h <;> first | (exfalso; simp_all) | cases h


theorem mapM_toB4_eval : ∀ (es es' : List Exp), es.mapM Exp.toB4 = .ok es' →
    ∀ st, es'.map (·.eval st) = es.map (·.eval st)
  | [], es', h, st => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | e :: es, es', h, st => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases he : e.toB4 with
    | error => simp [he] at h
    | ok e' =>
      cases hes : es.mapM Exp.toB4 with
      | error => simp [he, hes] at h
      | ok es'' =>
        simp [he, hes] at h; subst h
        simp [Exp.toB4_eval e e' he st, mapM_toB4_eval es es'' hes st]

theorem eval_ofList' (st : St) : ∀ es : List Exp,
    (Exp.ofList es).eval st = .list (es.map (·.eval st))
  | [] => rfl
  | e :: es => by simp [Exp.ofList, Exp.eval, eval_ofList' st es]

theorem Exp.eq_ofList_of_items : ∀ {e : Exp} {rs : List Exp}, e.items? = some rs → e = Exp.ofList rs
  | .nil, rs, h => by simp [Exp.items?] at h; subst h; rfl
  | .cons a r, rs, h => by
    simp only [Exp.items?, Option.map_eq_some_iff] at h
    obtain ⟨rs', hr, rfl⟩ := h
    rw [Exp.eq_ofList_of_items hr]; rfl
  | .lit _, _, h | .var _, _, h | .un _ _, _, h | .bin _ _ _, _, h | .index _ _, _, h
  | .cond _ _ _, _, h => by simp [Exp.items?] at h

theorem Exp.toB4Item_eval (e e' : Exp) (h : e.toB4Item = .ok e') (st : St) :
    e'.eval st = e.eval st := by
  unfold Exp.toB4Item at h
  split at h
  · rename_i rs hrs
    cases hm : rs.mapM Exp.toB4 with
    | error => simp [hm, bind, Except.bind] at h
    | ok rs' =>
      simp [hm, bind, Except.bind, pure, Except.pure] at h; subst h
      rw [Exp.eq_ofList_of_items hrs, eval_ofList', eval_ofList', mapM_toB4_eval rs rs' hm st]
  · exact Exp.toB4_eval e e' h st


theorem mapM_toB4Item_eval : ∀ (es es' : List Exp), es.mapM Exp.toB4Item = .ok es' →
    ∀ st, es'.map (·.eval st) = es.map (·.eval st)
  | [], es', h, st => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | e :: es, es', h, st => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases he : e.toB4Item with
    | error => simp [he] at h
    | ok e' =>
      cases hes : es.mapM Exp.toB4Item with
      | error => simp [he, hes] at h
      | ok es'' =>
        simp [he, hes] at h; subst h
        simp [Exp.toB4Item_eval e e' he st, mapM_toB4Item_eval es es'' hes st]

theorem toB4_fun {e e' : Exp} (h : e.toB4 = .ok e') : e'.eval = e.eval :=
  funext (Exp.toB4_eval e e' h)

theorem toB4_test {e e' : Exp} (h : e.toB4 = .ok e') : e'.test = e.test := by
  funext st; simp [Exp.test, Exp.toB4_eval e e' h st]

theorem divB4_items (op : BinOp) (a b : Exp) : (Exp.divB4 op a b).items? = none := by
  unfold Exp.divB4; split <;> (try split) <;> (try split) <;> rfl

theorem powB4_items (a : Exp) (n : ℕ) : (a.powB4 n).items? = none := by
  cases n <;> rfl

/-- What `toB4` makes is never a list literal. -/
theorem toB4_items : ∀ (e e' : Exp), e.toB4 = .ok e' → e'.items? = none := by
  intro e
  induction e using Exp.toB4.induct with
  | case11 op a b _ _ =>
    intro e' h
    simp only [Exp.toB4, bind, Except.bind] at h
    cases ha : a.toB4 <;> cases hb : b.toB4 <;> simp only [ha, hb, reduceCtorEq] at h
    cases op <;> simp only [Except.ok.injEq, reduceCtorEq] at h <;>
      first
      | (subst h; first | rfl | exact divB4_items _ _ _)
      | (split at h <;> (try split_ifs at h) <;>
          simp only [Except.ok.injEq, reduceCtorEq] at h <;> subst h <;>
          first | rfl | exact powB4_items _ _)
  | case17 =>
    intro e' h
    unfold Exp.toB4 at h
    split at h <;> first | (exfalso; simp_all) | cases h
  | _ =>
    intro e' h
    simp only [Exp.toB4, bind, Except.bind, pure, Except.pure] at h
    repeat' (split at h)
    all_goals first
      | (simp only [Except.ok.injEq, reduceCtorEq] at h; subst h; rfl)
      | (cases h; rfl)
      | (simp at h)
      | skip

open Aptop.ProgramTheory.CompileB4 in
/-- **The rewrites keep the program**: what `Stmt.toB4` makes of a statement means
the same program (`Stmt.toProg`). -/
theorem Stmt.toB4_toProg : ∀ (s s' : Stmt), s.toB4 = .ok s' → s'.toProg = s.toProg := by
  intro s
  induction s with
  | assign x e =>
    intro s' h
    simp only [Stmt.toB4] at h
    split at h
    · rename_i es hes
      cases hm : es.mapM Exp.toB4Item with
      | error => simp [hm, bind, Except.bind] at h
      | ok es' =>
        simp [hm, bind, Except.bind, pure, Except.pure] at h; subst h
        simp only [Stmt.toProg, Lang.assign]
        congr 1; funext st
        rw [Exp.eq_ofList_of_items hes, eval_ofList', eval_ofList', mapM_toB4Item_eval es es' hm st]
    · cases he : e.toB4 with
      | error => simp [he, bind, Except.bind] at h
      | ok e' =>
        simp [he, bind, Except.bind, pure, Except.pure] at h; subst h
        simp [Stmt.toProg, Lang.assign, toB4_fun he]
  | seq p q ihp ihq =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases hp : p.toB4 with
    | error => simp [hp] at h
    | ok p' =>
      cases hq : q.toB4 with
      | error => simp [hp, hq] at h
      | ok q' => simp [hp, hq, pure, Except.pure] at h; subst h; simp [Stmt.toProg, ihp p' hp, ihq q' hq]
  | cond c p q ihp ihq =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases hc : c.toB4 with
    | error => simp [hc] at h
    | ok c' =>
      cases hp : p.toB4 with
      | error => simp [hc, hp] at h
      | ok p' =>
        cases hq : q.toB4 with
        | error => simp [hc, hp, hq] at h
        | ok q' =>
          simp [hc, hp, hq, pure, Except.pure] at h; subst h
          simp [Stmt.toProg, ifThen, ihp p' hp, ihq q' hq, toB4_test hc]
  | loop c p ih =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases hc : c.toB4 with
    | error => simp [hc] at h
    | ok c' =>
      cases hp : p.toB4 with
      | error => simp [hc, hp] at h
      | ok p' =>
        simp [hc, hp, pure, Except.pure] at h; subst h
        simp [Stmt.toProg, Lang.loop, ih p' hp, toB4_test hc]
  | send ch e =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases he : e.toB4 with
    | error => simp [he] at h
    | ok e' => simp [he, pure, Except.pure] at h; subst h; rfl
  | scope x e p ih =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases he : e.toB4 with
    | error => simp [he] at h
    | ok e' =>
      cases hp : p.toB4 with
      | error => simp [he, hp] at h
      | ok p' =>
        simp [he, hp, pure, Except.pure] at h; subst h
        simp [Stmt.toProg, declare, ih p' hp, toB4_fun he]
  | store x i e =>
    intro s' h
    simp only [Stmt.toB4] at h
    split at h
    · rename_i is his
      cases hm : is.mapM Exp.toB4 with
      | error => simp [hm, bind, Except.bind] at h
      | ok is' =>
        cases he : e.toB4 with
        | error => simp [hm, he, bind, Except.bind] at h
        | ok e' =>
          simp [hm, he, bind, Except.bind, pure, Except.pure] at h; subst h
          simp only [Stmt.toProg, his, Exp.items?_ofList, Option.getD_some, assignIdx, toB4_fun he]
          congr 1; funext st
          have h2 : is'.map (fun i => (i.eval st).toInt) = is.map (fun i => (i.eval st).toInt) := by
            have := congrArg (List.map Value.toInt) (mapM_toB4_eval is is' hm st)
            simpa [List.map_map, Function.comp_def] using this
          rw [h2]
    · cases hi : i.toB4 with
      | error => simp [hi, bind, Except.bind] at h
      | ok i' =>
        cases he : e.toB4 with
        | error => simp [hi, he, bind, Except.bind] at h
        | ok e' =>
          simp [hi, he, bind, Except.bind, pure, Except.pure] at h; subst h
          rename_i hnone
          have hi' : i'.items? = none := toB4_items i i' hi
          simp [Stmt.toProg, hnone, hi', assignIdx, toB4_fun hi, toB4_fun he]
  | choice p q ihp ihq =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases hp : p.toB4 with
    | error => simp [hp] at h
    | ok p' =>
      cases hq : q.toB4 with
      | error => simp [hp, hq] at h
      | ok q' => simp [hp, hq, pure, Except.pure] at h; subst h; simp [Stmt.toProg, ihp p' hp, ihq q' hq]
  | ensure c =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases hc : c.toB4 with
    | error => simp [hc] at h
    | ok c' => simp [hc, pure, Except.pure] at h; subst h; simp [Stmt.toProg, Lang.ensure, toB4_test hc]
  | fill x es =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases hm : es.mapM Exp.toB4Item with
    | error => simp [hm] at h
    | ok es' =>
      simp [hm, pure, Except.pure] at h; subst h
      simp only [Stmt.toProg, Lang.assign]
      congr 1; funext st
      rw [eval_ofList', eval_ofList', mapM_toB4Item_eval es es' hm st]
  | prob a b p q ihp ihq =>
    intro s' h
    simp only [Stmt.toB4, bind, Except.bind] at h
    cases ha : a.toB4 with
    | error => simp [ha] at h
    | ok a' =>
      cases hb : b.toB4 with
      | error => simp [ha, hb] at h
      | ok b' =>
        cases hp : p.toB4 with
        | error => simp [ha, hb, hp] at h
        | ok p' =>
          cases hq : q.toB4 with
          | error => simp [ha, hb, hp, hq] at h
          | ok q' =>
            simp [ha, hb, hp, hq, pure, Except.pure] at h; subst h
            simp only [Stmt.toProg, probIf, ihp p' hp, ihq q' hq]
            congr 1; funext st; simp [ratio, Exp.toB4_eval a a' ha st, Exp.toB4_eval b b' hb st]
  | _ => intro s' h; simp [Stmt.toB4, pure, Except.pure] at h; subst h; rfl


/-- A program for b4: its processes (one, if there is no `||`), the named
statements they call, its variables, and its channels. -/
structure B4Program where
  /-- The processes. -/
  procs : List Stmt
  /-- The named statements. -/
  defs : List (ℕ × Stmt)
  /-- The variables: variable `k` is written `names[k]`. -/
  names : List String
  /-- The channels: name, variable, (unused) cursor variable. -/
  chans : List (String × ℕ × ℕ)

/-- Read a program for b4, the names given on the command line first, through the
language's own parser (`parseToksShadow`), after checking it as the interpreter
does. -/
def parseB4 (names : List String) (ts : Toks) : Except String B4Program := do
  let _ ← parseToksMode true names ts true
  let sh ← parseToksShadow names ts
  let procs ← sh.procs.mapM Stmt.toB4
  let defs ← sh.defs.mapM fun (k, p) => do .ok (k, ← p.toB4)
  if !(procs ++ defs.map (·.2)).any Stmt.hasProb then
    return ⟨procs, defs, sh.names, sh.chans⟩
  -- probabilistic choices, made deterministic over a hidden seed (`CompileProb`)
  if procs.length > 1 then
    throw "a probabilistic choice is compiled only for a program without ||"
  let z := sh.names.length
  .ok ⟨procs.map (·.det z), defs.map fun (k, p) => (k, p.det z), sh.names ++ ["#seed"], sh.chans⟩

/-! ### Running -/

/-- The variables a statement may assign, given those each named statement may.
A scope hides its own variable. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.writes (look : ℕ → List ℕ) : Stmt → List ℕ
  | .assign x _ | .store x _ _ | .fill x _ => [x]
  | .recv _ x | .check _ x => [x]
  | .seq p q | .cond _ p q | .choice p q => p.writes look ++ q.writes look
  | .loop _ p => p.writes look
  | .scope x _ p => (p.writes look).filter (· != x)
  | .call k => look k
  | _ => []

/-- The channels a statement outputs on (`true`) or inputs from, given those of
each named statement. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.comms (look : ℕ → List (Bool × ℕ)) :
    Stmt → List (Bool × ℕ)
  | .send c _ => [(true, c)]
  | .recv c _ | .check c _ => [(false, c)]
  | .seq p q | .cond _ p q | .choice p q => p.comms look ++ q.comms look
  | .loop _ p | .scope _ _ p => p.comms look
  | .call k => look k
  | _ => []

/-- Close a property of named statements under the calls they make: the least
solution, by iteration from nothing. -/
def closeDefs {α : Type} [BEq α] (defs : List (ℕ × Stmt)) (f : (ℕ → List α) → Stmt → List α) :
    ℕ → List (ℕ × List α) → List (ℕ × List α)
  | 0, w => w
  | n + 1, w =>
    let look := fun k => (w.lookup k).getD []
    let w' := defs.map fun (k, b) => (k, (f look b).eraseDups)
    if w' == w then w else closeDefs defs f n w'

/-- What each named statement may assign. -/
def B4Program.writesLook (bp : B4Program) : ℕ → List ℕ :=
  let w := closeDefs bp.defs Stmt.writes (bp.defs.length * (bp.names.length + 1) + 1) []
  fun k => (w.lookup k).getD []

/-- Where each named statement communicates. -/
def B4Program.commsLook (bp : B4Program) : ℕ → List (Bool × ℕ) :=
  let w := closeDefs bp.defs Stmt.comms (bp.defs.length * (2 * bp.chans.length + 1) + 1) []
  fun k => (w.lookup k).getD []

/-- Whether an expression is a binary, by its form. -/
def Exp.isBin : Exp → Bool
  | .lit (.bool _) | .un .not _ => true
  | .bin op _ _ => op == .eq || op == .lt || op == .and || op == .or || op == .rlt
  | .cond _ a b => a.isBin && b.isBin
  | _ => false

/-- The expressions a statement assigns to `x`. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.assignsTo (x : ℕ) : Stmt → List Exp
  | .assign y e => if x = y then [e] else []
  | .seq p q | .cond _ p q | .choice p q => p.assignsTo x ++ q.assignsTo x
  | .loop _ p | .scope _ _ p => p.assignsTo x
  | _ => []

/-- A variable every assignment of which is a binary, so it is shown as one. -/
def B4Program.isBinVar (bp : B4Program) (x : ℕ) : Bool :=
  let es := (bp.procs ++ bp.defs.map (·.2)).flatMap (·.assignsTo x)
  !es.isEmpty && es.all Exp.isBin

/-- The variables an expression indexes, or takes the length of. -/
def Exp.arrs : Exp → List ℕ
  | .un .len (.var x) => [x]
  | .index (.var x) i => x :: i.arrs
  | .index a i => a.arrs ++ i.arrs
  | .bin _ a b => a.arrs ++ b.arrs
  | .un _ a => a.arrs
  | .cond c a b => c.arrs ++ a.arrs ++ b.arrs
  | _ => []

/-- The expressions of a statement. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.exps : Stmt → List Exp
  | .assign _ e | .send _ e | .ensure e => [e]
  | .store _ i e => [i, e]
  | .fill _ es => es
  | .seq p q | .choice p q => p.exps ++ q.exps
  | .cond c p q => c :: p.exps ++ q.exps
  | .loop c p => c :: p.exps
  | .scope _ e p => e :: p.exps
  | _ => []

/-- Whether the branches of each conditional expression are short enough for the
relative hops (`h0`, at most 127 bytes) its code is made of. -/
def Exp.hopsOk (L : Layout) : Exp → Bool
  | .cond c a b => c.hopsOk L && a.hopsOk L && b.hopsOk L &&
      (ecode L a).length + 9 < 128 && (ecode L b).length + 2 < 128
  | .bin _ a b => a.hopsOk L && b.hopsOk L
  | .un _ a => a.hopsOk L
  | .index _ i => i.hopsOk L
  | _ => true

/-- The variables a statement uses as arrays. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.arrs : Stmt → List ℕ
  | .assign _ e | .send _ e => e.arrs
  | .store x i e => x :: i.arrs ++ e.arrs
  | .fill x es => x :: es.flatMap Exp.arrs
  | .seq p q => p.arrs ++ q.arrs
  | .cond c p q => c.arrs ++ p.arrs ++ q.arrs
  | .loop c p => c.arrs ++ p.arrs
  | .scope _ e p => e.arrs ++ p.arrs
  | .choice p q => p.arrs ++ q.arrs
  | .ensure c => c.arrs
  | _ => []

/-- The lists a statement assigns whole: each variable with how many items. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.fills : Stmt → List (ℕ × ℕ)
  | .fill x es => [(x, es.length)]
  | .seq p q | .cond _ p q | .choice p q => p.fills ++ q.fills
  | .loop _ p | .scope _ _ p => p.fills
  | _ => []

/-- The list literals a statement assigns, with the variables they go to. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.fillsOf : Stmt → List (ℕ × List Exp)
  | .fill x es => [(x, es)]
  | .seq p q | .cond _ p q | .choice p q => p.fillsOf ++ q.fillsOf
  | .loop _ p | .scope _ _ p => p.fillsOf
  | _ => []

/-- The assignments `x:= y` of one variable to another. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.copies : Stmt → List (ℕ × ℕ)
  | .assign x (.var y) => [(x, y)]
  | .seq p q | .cond _ p q | .choice p q => p.copies ++ q.copies
  | .loop _ p | .scope _ _ p => p.copies
  | _ => []

/-- Each `A:= B` of arrays with `cap` cells as `A:= [B 0; …; B (cap-1)]`. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.expandCopies (capOf : ℕ → Option ℕ) : Stmt → Stmt
  | .assign x (.var y) =>
    match capOf x, capOf y with
    | some c, some _ => .fill x ((List.range c).map fun j => .index (.var y) (.lit (.int j)))
    | _, _ => .assign x (.var y)
  | .seq p q => .seq (p.expandCopies capOf) (q.expandCopies capOf)
  | .cond c p q => .cond c (p.expandCopies capOf) (q.expandCopies capOf)
  | .choice p q => .choice (p.expandCopies capOf) (q.expandCopies capOf)
  | .loop c p => .loop c (p.expandCopies capOf)
  | .scope x e p => .scope x e (p.expandCopies capOf)
  | p => p

/-- The variables a statement gives a whole new value: by assignment, input, or
a scope. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.wholes : Stmt → List ℕ
  | .assign x _ | .recv _ x | .check _ x => [x]
  | .seq p q | .cond _ p q | .choice p q => p.wholes ++ q.wholes
  | .loop _ p => p.wholes
  | .scope x _ p => x :: p.wholes
  | _ => []

/-- A two-dimensional array of `r` rows of `c` items, by rows: item `A i j` is
item `i × c + j`; `#A` is `r` and `#(A i)` is `c`. -/
def Exp.flat2 (dims : ℕ → Option (ℕ × ℕ)) : Exp → Exp
  | .index (.index (.var x) i) j =>
    match dims x with
    | some (_, c) => .index (.var x) (.bin .add (.bin .mul (i.flat2 dims) (.lit (.int c))) (j.flat2 dims))
    | none => .index (.index (.var x) (i.flat2 dims)) (j.flat2 dims)
  | .un .len (.index (.var x) i) =>
    match dims x with
    | some (_, c) => .lit (.int c)
    | none => .un .len (.index (.var x) (i.flat2 dims))
  | .un .len (.var x) =>
    match dims x with
    | some (r, _) => .lit (.int r)
    | none => .un .len (.var x)
  | .un op a => .un op (a.flat2 dims)
  | .bin op a b => .bin op (a.flat2 dims) (b.flat2 dims)
  | .index a i => .index (a.flat2 dims) (i.flat2 dims)
  | .cond c a b => .cond (c.flat2 dims) (a.flat2 dims) (b.flat2 dims)
  | .cons a r => .cons (a.flat2 dims) (r.flat2 dims)
  | e => e

/-- A statement with its two-dimensional arrays laid out by rows. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.flat2 (dims : ℕ → Option (ℕ × ℕ)) : Stmt → Stmt
  | .assign x e => .assign x (e.flat2 dims)
  | .seq p q => .seq (p.flat2 dims) (q.flat2 dims)
  | .cond c p q => .cond (c.flat2 dims) (p.flat2 dims) (q.flat2 dims)
  | .loop c p => .loop (c.flat2 dims) (p.flat2 dims)
  | .send ch e => .send ch (e.flat2 dims)
  | .scope x e p => .scope x (e.flat2 dims) (p.flat2 dims)
  | .store x i e =>
    match dims x, i.items? with
    | some (_, c), some [i, j] =>
      .store x (.bin .add (.bin .mul (i.flat2 dims) (.lit (.int c))) (j.flat2 dims)) (e.flat2 dims)
    | _, _ => .store x (i.flat2 dims) (e.flat2 dims)
  | .fill x es =>
    match dims x with
    | some _ => .fill x ((es.flatMap fun r => r.items?.getD [r]).map (·.flat2 dims))
    | none => .fill x (es.map (·.flat2 dims))
  | .choice p q => .choice (p.flat2 dims) (q.flat2 dims)
  | .ensure c => .ensure (c.flat2 dims)
  | p => p

/-- Each expression of a statement changed by `f`. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.mapExp (f : Exp → Exp) : Stmt → Stmt
  | .assign x e => .assign x (f e)
  | .seq p q => .seq (p.mapExp f) (q.mapExp f)
  | .cond c p q => .cond (f c) (p.mapExp f) (q.mapExp f)
  | .loop c p => .loop (f c) (p.mapExp f)
  | .send ch e => .send ch (f e)
  | .scope x e p => .scope x (f e) (p.mapExp f)
  | .store x i e => .store x (f i) (f e)
  | .fill x es => .fill x (es.map f)
  | .choice p q => .choice (p.mapExp f) (q.mapExp f)
  | .ensure c => .ensure (f c)
  | .guard c => .guard (f c)
  | .prob a b p q => .prob (f a) (f b) (p.mapExp f) (q.mapExp f)
  | p => p

/-- Whether an expression is a real, given which variables (`rv`) and arrays
(`ra`) hold reals: the language's operators are on reals when an operand is one. -/
def Exp.realB (rv ra : ℕ → Bool) : Exp → Bool
  | .lit (.real _) => true
  | .var x => rv x
  | .index (.var x) _ => ra x
  | .bin op a b =>
    [BinOp.rdiv, .radd, .rsub, .rmul].contains op ||
      ([BinOp.add, .sub, .mul].contains op && (a.realB rv ra || b.realB rv ra))
  | .un .neg a => a.realB rv ra
  | .un .toReal _ | .un .rneg _ => true
  | .cond _ a b => a.realB rv ra || b.realB rv ra
  | _ => false

/-- An expression with the operators on reals made explicit, as b4 needs them:
`+ – × <` on a real become `fa fs fm fl`, an integer meeting a real is converted
(`fi`), and `-x` on a real flips the sign bit. The floor of an integer is the
integer, and `prepare` refuses the floor of anything else before this. -/
def Exp.realize (rv ra : ℕ → Bool) : Exp → Exp
  | .bin op a b =>
    let r := a.realB rv ra || b.realB rv ra
    let toR := fun (e : Exp) (e' : Exp) => if e.realB rv ra then e' else .un .toReal e'
    let a' := a.realize rv ra
    let b' := b.realize rv ra
    match op with
    | .add => if r then .bin .radd (toR a a') (toR b b') else .bin .add a' b'
    | .sub => if r then .bin .rsub (toR a a') (toR b b') else .bin .sub a' b'
    | .mul => if r then .bin .rmul (toR a a') (toR b b') else .bin .mul a' b'
    | .lt => if r then .bin .rlt (toR a a') (toR b b') else .bin .lt a' b'
    | .rdiv => .bin .rdiv (toR a a') (toR b b')
    | op => .bin op a' b'
  | .un .neg a => if a.realB rv ra then .un .rneg (a.realize rv ra) else .un .neg (a.realize rv ra)
  | .un .floor a => a.realize rv ra
  | .un op a => .un op (a.realize rv ra)
  | .index a i => .index (a.realize rv ra) (i.realize rv ra)
  | .cond c a b => .cond (c.realize rv ra) (a.realize rv ra) (b.realize rv ra)
  | .cons a r => .cons (a.realize rv ra) (r.realize rv ra)
  | e => e

/-- Each variable with the expressions assigned to it whole, and each array with
the items stored in it. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.assigned : Stmt → List (ℕ × Exp) × List (ℕ × Exp)
  | .assign x e => ([(x, e)], [])
  | .scope x e p => let (a, b) := p.assigned; ((x, e) :: a, b)
  | .store x _ e => ([], [(x, e)])
  | .fill x es => ([], es.map (x, ·))
  | .seq p q | .cond _ p q | .choice p q | .prob _ _ p q =>
    let (a, b) := p.assigned; let (c, d) := q.assigned; (a ++ c, b ++ d)
  | .loop _ p => p.assigned
  | _ => ([], [])

/-- Which variables and arrays hold reals: those that start with one, or are
assigned one (the least such sets, by iteration); and the first variable or array
that would hold both kinds, which b4 cannot keep. -/
def B4Program.reals (bp : B4Program) (s : St) : (ℕ → Bool) × (ℕ → Bool) × Option ℕ :=
  let (vs, as) := ((bp.procs ++ bp.defs.map (·.2)).map Stmt.assigned).foldl
    (fun (a, b) (c, d) => (a ++ c, b ++ d)) ([], [])
  -- the sets as lists, so that each round costs the same
  let xs := List.range bp.names.length
  let rv₀ := xs.filter fun x => (s x).isReal
  let ra₀ := xs.filter fun x => (s x).toList.any (·.isReal)
  let step := fun ((rv, ra) : List ℕ × List ℕ) =>
    let rvf := fun x => rv.contains x
    let raf := fun x => ra.contains x
    ((rv ++ (vs.filter fun (_, e) => e.realB rvf raf).map (·.1)).eraseDups,
     (ra ++ (as.filter fun (_, e) => e.realB rvf raf).map (·.1)).eraseDups)
  let (rvs, ras) := (List.range (vs.length + as.length + 1)).foldl (fun r _ => step r) (rv₀, ra₀)
  let rv := fun x => rvs.contains x
  let ra := fun x => ras.contains x
  let ints := fun (e : Exp) => !e.realB rv ra && !(match e with | .lit (.int _) => true | _ => false)
  let mixed := (vs.find? fun (x, e) => rv x && ints e).map (·.1) <|>
    (as.find? fun (x, e) => ra x && ints e).map (·.1)
  (rv, ra, mixed)

/-- Whether an expression may have a value that is not an integer, given which
variables (`v`) and arrays (`a`) may hold one. A b4 word does not say what kind of
value it keeps, so `floor` needs to know this before the program runs. -/
def Exp.mayNonInt (v a : ℕ → Bool) : Exp → Bool
  | .lit (.int _) => false
  | .var x => v x
  | .index (.var x) _ => a x
  -- an item of a row: judged once the rows are laid out, when it is `.index (.var x) _`
  | .index (.index _ _) _ => false
  | .un .neg e => e.mayNonInt v a
  | .un .len _ | .un .floor _ | .un .floorLog _ => false
  | .bin op e e' =>
    if [BinOp.add, .sub, .mul].contains op then e.mayNonInt v a || e'.mayNonInt v a
    else !(op == .div || op == .mod)
  | .cond _ e e' => e.mayNonInt v a || e'.mayNonInt v a
  | _ => true

/-- Whether an expression takes `floor e` or `floor (log e)` of an `e` that may be
something other than an integer. -/
def Exp.floorsNonInt (v a : ℕ → Bool) : Exp → Bool
  | .un op e => ((op == .floor || op == .floorLog) && e.mayNonInt v a) || e.floorsNonInt v a
  | .bin _ e e' | .index e e' | .cons e e' => e.floorsNonInt v a || e'.floorsNonInt v a
  | .cond c e e' => c.floorsNonInt v a || e.floorsNonInt v a || e'.floorsNonInt v a
  | _ => false

/-- Where the messages of a statement go: each channel with the expressions sent on
it, each channel with the variables that receive from it, and the variables that keep
the answer to a `√c`. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.messages :
    Stmt → List (ℕ × Exp) × List (ℕ × ℕ) × List ℕ
  | .send ch e => ([(ch, e)], [], [])
  | .recv ch x => ([], [(ch, x)], [])
  | .check _ q => ([], [], [q])
  | .seq p q | .cond _ p q | .choice p q | .prob _ _ p q =>
    let (a, b, c) := p.messages; let (a', b', c') := q.messages; (a ++ a', b ++ b', c ++ c')
  | .loop _ p | .scope _ _ p => p.messages
  | _ => ([], [], [])

/-- Which variables and which arrays may hold a value that is not an integer: those
that start with one, or may be given one by an assignment, by a copy `x:= y` of an
array or by a message, and each variable that is an array (the least such sets, by
iteration). -/
def B4Program.nonInts (bp : B4Program) (s : St) : (ℕ → Bool) × (ℕ → Bool) :=
  let ss := bp.procs ++ bp.defs.map (·.2)
  let vs := ss.flatMap (·.assigned.1)
  let as := ss.flatMap (·.assigned.2)
  let copies := ss.flatMap Stmt.copies
  let sends := ss.flatMap (·.messages.1)
  let recvs := ss.flatMap (·.messages.2.1)
  let isInt : Value → Bool := fun | .int _ => true | _ => false
  let xs := List.range bp.names.length
  -- a channel's variable starts with its script, which is its messages, not a value of its own
  let script := fun x => bp.chans.any (·.2.1 == x)
  let v₀ := xs.filter (fun x => !isInt (s x) && !script x) ++ ss.flatMap Stmt.arrs ++
    ss.flatMap (·.messages.2.2)
  let a₀ := xs.filter fun x => (s x).toList.any (!isInt ·)
  let c₀ := (List.range bp.chans.length).filter fun c =>
    (bp.chans[c]?).any fun (_, M, _) => (s M).toList.any (!isInt ·)
  let step := fun ((v, a, c) : List ℕ × List ℕ × List ℕ) =>
    let non := Exp.mayNonInt v.contains a.contains
    ((v ++ (vs.filter (non ·.2)).map (·.1) ++ (recvs.filter (c.contains ·.1)).map (·.2)).eraseDups,
     (a ++ (as.filter (non ·.2)).map (·.1) ++ (copies.filter (a.contains ·.2)).map (·.1)).eraseDups,
     (c ++ (sends.filter (non ·.2)).map (·.1)).eraseDups)
  -- each round that is not the last adds a variable, an array or a channel
  let rounds := 2 * bp.names.length + bp.chans.length + 1
  let (v, a, _) := (List.range rounds).foldl (fun t _ => step t) (v₀.eraseDups, a₀, c₀)
  (v.contains, a.contains)

/-- Each `floor (log a)` of an integer as the sum of comparisons that is its value
(`floorLogB4_eval`). -/
def Exp.expandLog : Exp → Exp
  | .un .floorLog a => a.expandLog.floorLogB4 30
  | .un op a => .un op a.expandLog
  | .bin op a b => .bin op a.expandLog b.expandLog
  | .index a i => .index a.expandLog i.expandLog
  | .cond c a b => .cond c.expandLog a.expandLog b.expandLog
  | .cons a r => .cons a.expandLog r.expandLog
  | e => e

/-- Whether the compiler has code for an expression. -/
def Exp.b4Ok : Exp → Bool
  | .lit (.int _) | .lit (.bool _) | .var _ => true
  | .lit (.real _) => true
  | .bin op a b =>
    [BinOp.add, .sub, .mul, .div, .mod, .eq, .lt, .and, .or, .radd, .rsub, .rmul, .rdiv,
      .rlt].contains op && a.b4Ok && b.b4Ok
  | .un .neg a | .un .not a | .un .toReal a | .un .rneg a | .un .floorLog a => a.b4Ok
  | .un .len (.var _) => true
  | .index (.var _) i => i.b4Ok
  | .cond c a b => c.b4Ok && a.b4Ok && b.b4Ok
  | _ => false

/-- The rows and items per row of each two-dimensional array: from the list of
lists it starts with, or else from a literal list of lists assigned to it. -/
def B4Program.dims (bp : B4Program) (s : St) : ℕ → Option (ℕ × ℕ) := fun x =>
  let rowsOf := fun (rs : List Value) => match rs with
    | .list r :: _ => some (rs.length, r.length)
    | _ => none
  match s x with
  | .list rs => rowsOf rs
  | _ =>
    ((bp.procs ++ bp.defs.map (·.2)).flatMap Stmt.fillsOf).findSome? fun (y, es) =>
      if y != x then none else
      match es with
      | r :: _ => match r.items? with
        | some items => some (es.length, items.length)
        | none => none
      | [] => none

/-- Refuse `floor` of what may not be an integer: it is nothing to do for an integer,
and b4 cannot do it for another value. -/
def B4Program.checkFloors (bp : B4Program) (s : St) : Except String Unit :=
  let (v, a) := bp.nonInts s
  if (bp.procs ++ bp.defs.map (·.2)).any fun p => p.exps.any (Exp.floorsNonInt v a) then
    .error "the b4 compiler takes floor e and floor (log e) only of an integer e: b4 has no \
      instruction from a real to an integer, and a word does not say if it is a binary"
  else .ok ()

/-- List the items a statement assigns: with each store in an array `x` that has a
mark array `m x`, also store `1` in the same item of `m x`. The index has been
checked, and is computed again before anything it reads has changed. -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.marking (m : ℕ → Option ℕ) : Stmt → Stmt
  | .store x i e => match m x with
    | some k => .seq (.store k i (Exp.lit (.int 1))) (.store x i e)
    | none => .store x i e
  | .fill x es => match m x with
    | some k => .seq (.fill k (es.map fun _ => Exp.lit (.int 1))) (.fill x es)
    | none => .fill x es
  | .seq p q => .seq (p.marking m) (q.marking m)
  | .cond c p q => .cond c (p.marking m) (q.marking m)
  | .choice p q => .choice (p.marking m) (q.marking m)
  | .prob a b p q => .prob a b (p.marking m) (q.marking m)
  | .loop c p => .loop c (p.marking m)
  | .scope x e p => .scope x e (p.marking m)
  | p => p

/-- The name of the mark array of an array, which no program can write. -/
def markName (w : String) : String := "#" ++ w ++ ".items"

/-- Get a program ready for b4's arrays, which keep their length: find the arrays
(the variables indexed, measured with `#`, assigned a list literal, or copied to
or from one) and their lengths (the list each starts with, or else the literal
assigned to it, or else the array copied to it); check every literal and copy has
that length; write each copy `A:= B` as `A:= [B 0; …]`; and start an array that
does not start as a list as that many zeros. The machines share no memory, so an
array that two processes assign is an array of each: each machine then marks the
items it assigns in a hidden array, from which the result is put together. -/
def B4Program.prepare (bp : B4Program) (s : St) (seed : ℕ := 1) :
    Except String (B4Program × St × List (ℕ × ℕ) × List ℕ) := do
  -- the seed of the probabilistic choices: anything from 1 to 2³¹ – 2
  let s := match bp.names.idxOf? "#seed" with
    | some z => Function.update s z (.int (seed % 2147483646 + 1))
    | none => s
  -- two-dimensional arrays, by rows
  let dims := bp.dims s
  let name := fun x => bp.names.getD x "?"
  let ds := (List.range bp.names.length).filterMap fun x => (dims x).map (x, ·)
  for (x, r, c) in ds do
    let lits : List (ℕ × List Exp) := (bp.procs ++ bp.defs.map (·.2)).flatMap Stmt.fillsOf
    let rows : List ℕ := match s x with
      | .list rs => rs.map fun (v : Value) => v.toList.length
      | _ => lits.flatMap fun (y, es) =>
          if y == x then es.map fun (r : Exp) => (r.items?.map List.length).getD 0 else []
    if rows.any (· != c) then
      throw s!"the rows of {name x} must all have {c} items"
    if (((bp.procs ++ bp.defs.map (·.2)).flatMap Stmt.fillsOf).filter (·.1 == x)).any
        (·.2.length != r) then
      throw s!"b4's arrays keep their length: {name x} has {r} rows"
  -- `floor` twice: here a row `A i` is still a list, and below each item is `A k`
  bp.checkFloors s
  let bp : B4Program := ⟨bp.procs.map (·.flat2 dims), bp.defs.map fun (k, p) => (k, p.flat2 dims),
    bp.names, bp.chans⟩
  let s : St := fun x => match dims x, s x with
    | some _, .list rs => .list (rs.flatMap (·.toList))
    | _, v => v
  bp.checkFloors s
  -- reals: the operators on them made explicit, integer literals given to them made reals
  let (rv, ra, mixed) := bp.reals s
  if let some x := mixed then
    throw s!"{name x} holds both integers and reals, but a b4 variable keeps one kind"
  let lit := fun (rv : Bool) (e : Exp) => match rv, e with
    | true, .lit (.int k) => Exp.lit (.real (Real32.ofInt k))
    | _, e => e
  let fixAssigns : Stmt → Stmt := fun p =>
    let rec go : Stmt → Stmt
      | .assign x e => .assign x (lit (rv x) e)
      | .scope x e p => .scope x (lit (rv x) e) (go p)
      | .store x i e => .store x i (lit (ra x) e)
      | .fill x es => .fill x (es.map (lit (ra x)))
      | .seq p q => .seq (go p) (go q)
      | .cond c p q => .cond c (go p) (go q)
      | .choice p q => .choice (go p) (go q)
      | .prob a b p q => .prob a b (go p) (go q)
      | .loop c p => .loop c (go p)
      | p => p
    (go p).mapExp (Exp.realize rv ra)
  let bp : B4Program := ⟨bp.procs.map fixAssigns, bp.defs.map fun (k, p) => (k, fixAssigns p),
    bp.names, bp.chans⟩
  let s : St := fun x => match s x with
    | .int k => if rv x then .real (Real32.ofInt k) else .int k
    | .list vs => if ra x then .list (vs.map fun v => .real v.toReal) else .list vs
    | v => v
  for p in bp.procs ++ bp.defs.map (·.2) do
    if !(p.exps.all Exp.b4Ok) then
      throw "the b4 compiler takes only integers, binaries, variables, items of arrays and \
        their lengths (a two-dimensional array must start as a list of lists, or be assigned one)"
  let ss := bp.procs ++ bp.defs.map (·.2)
  let fills := ss.flatMap Stmt.fills
  let copies := ss.flatMap Stmt.copies
  let name := fun x => bp.names.getD x "?"
  let arrs₀ := (ss.flatMap Stmt.arrs).eraseDups
  let grow := fun (a : List ℕ) => (a ++ copies.filterMap fun (x, y) =>
    if a.contains x then some y else if a.contains y then some x else none).eraseDups
  let arrs := (List.range (copies.length + 1)).foldl (fun a _ => grow a) arrs₀
  let cap₀ : ℕ → Option ℕ := fun x => match s x with
    | .list vs => some vs.length
    | _ => (fills.find? (·.1 == x)).map (·.2)
  let step := fun (c : ℕ → Option ℕ) (x : ℕ) => match c x with
    | some k => some k
    | none => (copies.findSome? fun (a, b) => if a == x then c b else if b == x then c a else none)
  let capOf := (List.range (copies.length + 1)).foldl (fun c _ => fun x => step c x) cap₀
  let capOf := fun x => if arrs.contains x then capOf x else none
  for x in arrs do
    match capOf x with
    | none => throw s!"{name x} is used as an array, so it must start as a list or be assigned one"
    | some k =>
      for (y, l) in fills do
        if y == x && l != k then
          throw s!"b4's arrays keep their length: {name x} has {k} items, so it cannot be assigned a list of {l}"
  for (x, y) in copies do
    if arrs.contains x && capOf x != capOf y then
      throw s!"b4's arrays keep their length: {name x} and {name y} have different lengths"
  -- a check before every access to an array, that the index is inside it; and then
  -- `floor (log a)`, which computes `a` many times, so that `a` is checked once
  let procs := bp.procs.map fun p => ((p.expandCopies capOf).guarded capOf).mapExp Exp.expandLog
  let defs := bp.defs.map fun (k, p) =>
    (k, ((p.expandCopies capOf).guarded capOf).mapExp Exp.expandLog)
  let bp' : B4Program := ⟨procs, defs, bp.names, bp.chans⟩
  let s' : St := fun x => match capOf x, s x with
    | some k, .int _ => .list (List.replicate k (.int 0))
    | some k, .bool _ => .list (List.replicate k (.int 0))
    | _, v => v
  let marked : List ℕ := arrs.filter fun x =>
    (bp'.procs.filter fun p => (p.writes bp'.writesLook).contains x).length > 1
  let mark : ℕ → Option ℕ := fun x => (marked.idxOf? x).map (bp.names.length + ·)
  let bp' : B4Program := ⟨bp'.procs.map (·.marking mark), bp'.defs.map fun (k, p) => (k, p.marking mark),
    bp.names ++ marked.map fun x => markName (name x), bp.chans⟩
  let s' : St := (marked.zipIdx bp.names.length).foldl (fun s (x, k) =>
    Function.update s k (.list (List.replicate ((capOf x).getD 0) (.int 0)))) s'
  for p in bp'.procs ++ bp'.defs.map (·.2) do
    if sdepth p > STACKSZ then
      throw "a list literal or array copy is too long for b4's stack of 256 words"
  .ok (bp', s', ds.map (fun (x, _, c) => (x, c)),
    (List.range bp.names.length).filter fun x => rv x || ra x)

/-- The array variables, each with as many cells as its list starts with. -/
def B4Program.arrays (bp : B4Program) (s : St) : List (ℕ × ℕ) :=
  ((bp.procs ++ bp.defs.map (·.2)).flatMap Stmt.arrs).eraseDups.map fun x => (x, (s x).toList.length)

/-- The layout: the named statements from `0x100`, each process's code after
them, the variables' cells above the longest, then the arrays'. -/
def B4Program.layout (bp : B4Program) (s : St) : Layout :=
  let L₀ := Layout.build 0 bp.names.length bp.defs (bp.arrays s)
  Layout.build (L₀.start + (bp.procs.map (slen L₀ ·)).foldl max 0 + 16) bp.names.length bp.defs
    (bp.arrays s)

/-- The network the processes make, with the command line's input on the
channels no process writes. -/
def B4Program.toSNet (bp : B4Program) (s : St) : SNet :=
  let cs := bp.procs.map (·.comms bp.commsLook)
  let outs := cs.map fun l => (l.filterMap fun (b, c) => if b then some c else none).eraseDups
  { procs := (bp.procs.zip (outs.zip cs)).map fun (p, o, l) =>
      ⟨p, o, (l.filterMap fun (b, c) => if b then none else some c).eraseDups⟩
    input := fun c => if outs.any (·.contains c) then [] else
      match bp.chans[c]? with
      | some (_, M, _) => (s M).toList.map fun v => (v, 0)
      | none => []
    defs := fun k => (bp.defs.lookup k).getD .ok }

/-- How a run on b4 ended. -/
inductive B4Status where
  /-- Every machine halted. -/
  | halted
  /-- No machine can move, and some have not halted: a deadlock. -/
  | deadlock
  /-- The fuel ran out. -/
  | running
  /-- Backtracking failed: every choice ends in a false `ensure`. -/
  | failed
  /-- Backtracking ran out of room for choice points. -/
  | full
  /-- A run-time check failed: an index left its array. -/
  | fault
  deriving DecidableEq, Repr

/-- A word as an integer. -/
def B4Program.value (w : UInt32) : ℤ := toInt32 w

/-- What a run on b4 shows: how it ended, the time, each variable that is not
hidden or a channel's, and each channel's script. -/
structure B4Outcome where
  /-- How it ended. -/
  status : B4Status
  /-- The time it ended (when the last machine did). -/
  time : ℕ
  /-- The variables. -/
  vars : List (String × ℤ)
  /-- The scripts, values with the times they were sent. -/
  scripts : List (String × List (ℤ × ℕ))
  /-- The arrays. -/
  arrays : List (String × List ℤ) := []
  /-- The items per row of each two-dimensional array (its items are by rows). -/
  cols : List (String × ℕ) := []
  /-- The variables and arrays that hold reals (their words are the reals' bits). -/
  reals : List String := []
  /-- The item of an array that two processes both assigned, if there is one: then
  there is no poststate, and the array shown has the first one's. -/
  clash : Option String := none
  deriving DecidableEq, Repr

/-- Whether a statement backtracks (`or`, `ensure`). -/
def _root_.Aptop.ProgramTheory.CompileB4.Stmt.backtracks : Stmt → Bool
  | .choice _ _ | .ensure _ => true
  | .seq p q | .cond _ p q => p.backtracks || q.backtracks
  | .loop _ p | .scope _ _ p => p.backtracks
  | _ => false

/-- A value as b4 holds it, read back as an integer: a binary is `-1` or `0`. -/
def Value.b4Int : Value → ℤ
  | .int k => k
  | .bool b => if b then -1 else 0
  | .list _ => 0
  | .real x => toInt32 x
  | .rat q => toInt32 (Real32.ofRat q)

/-- Run a program that backtracks: on one machine, with as many choice points
as fit above the cells (`CompileBT`). -/
def B4Program.runBT (bp : B4Program) (s : St) (fuel : ℕ) (seed : ℕ := 1) :
    Except String B4Outcome := do
  let (bp, s, cols, reals) ← bp.prepare s seed
  let p ← match bp.procs with
    | [p] => pure p
    | _ => throw "backtracking ('or', 'ensure') is compiled only for a program without ||"
  if !bp.chans.isEmpty then throw "backtracking ('or', 'ensure') is compiled only for a program without channels"
  let L₀ := bp.layout s
  let name := fun x => bp.names.getD x "?"
  for (x, _) in L₀.arrays do
    match s x with
    | .list _ => pure ()
    | _ => throw s!"{name x} is used as an array, so it must start as a list"
    if (bp.procs ++ bp.defs.map (·.2)).any (·.wholes.contains x) then
      throw s!"the b4 compiler changes the array {name x} only item by item, not as a whole"
  for e in (bp.procs ++ bp.defs.map (·.2)).flatMap Stmt.exps do
    if !e.hopsOk L₀ then
      throw "a conditional expression is too long for b4's relative hops; use an if statement"
  let used := L₀.base + 4 * (L₀.W + 5) + 16
  if used > MAXBYTE then throw "the program and its variables do not fit in b4's 64 KB"
  let k := min 64 ((MAXBYTE - used) / (4 * (L₀.W + 1)))
  if k = 0 then throw "no room in b4's 64 KB to keep a choice point"
  let L := { L₀ with choices := k }
  let m := runN (fuel * 10000) (load L p s)
  let flag := toInt32 (getVal m.mem (L.base + 4 * (L.W + 4)))
  let st := if getRST m != 0 then B4Status.running else if dstack m == [FAULT] then .fault
    else if flag == -1 then .failed else if flag == -2 then .full else .halted
  let isArr := fun k => L.arrays.any (·.1 == k)
  let value := fun x => B4Program.value (getVal m.mem (L.addr x))
  let cells := fun x => match L.arrayAt x with
    | some (a₀, cap) => (List.range cap).map fun j => B4Program.value (getVal m.mem (a₀ + 4 * j))
    | none => []
  .ok ⟨st, 0,
    (bp.names.zipIdx.filter fun (n, k) => !n.startsWith "#" && !isArr k).map fun (n, k) => (n, value k),
    [], (bp.names.zipIdx.filter fun (n, k) => !n.startsWith "#" && isArr k).map
      fun (n, k) => (n, cells k),
    cols.map (fun (x, c) => (bp.names.getD x "?", c)), reals.map (bp.names.getD · "?"), none⟩

/-- Run on b4: compile and load each process, run the swarm (a lone process is a
swarm of one), and read back the result. -/
def B4Program.run (bp : B4Program) (s : St) (fuel : ℕ) (seed : ℕ := 1) :
    Except String B4Outcome := do
  if (bp.procs ++ bp.defs.map (·.2)).any (·.backtracks) then return ← bp.runBT s fuel seed
  let (bp, s, cols, reals) ← bp.prepare s seed
  let L := bp.layout s
  let name := fun x => bp.names.getD x "?"
  for (x, _) in L.arrays do
    match s x with
    | .list _ => pure ()
    | _ => throw s!"{name x} is used as an array, so it must start as a list"
    if (bp.procs ++ bp.defs.map (·.2)).any (·.wholes.contains x) then
      throw s!"the b4 compiler changes the array {name x} only item by item, not as a whole"
  for e in (bp.procs ++ bp.defs.map (·.2)).flatMap Stmt.exps do
    if !e.hopsOk L then
      throw "a conditional expression is too long for b4's relative hops; use an if statement"
  if !(L.base + 4 * L.n + 4 * cellsOf L.arrays + 16 ≤ MAXBYTE) then
    throw "the program and its variables do not fit in b4's 64 KB"
  let net := bp.toSNet s
  for c in [0:bp.chans.length] do
    if (net.procs.filter fun pr => pr.outs.contains c).length > 1 then
      throw s!"channel {(bp.chans[c]?.map (·.1)).getD "?"} is written by two processes"
  let w := (net.load L s).runK fuel
  let st :=
    if w.ms.any (fun m => getRST m == 0 && dstack m == [FAULT]) then B4Status.fault
    else if w.ms.all (getRST · != 1) then B4Status.halted
    else if w.sweep.2 || w.settle.isSome then .running else .deadlock
  let owner := fun x => bp.procs.findIdx? (·.writes bp.writesLook |>.contains x)
  let value := fun x => match owner x with
    | some i => ((w.ms[i]?).map fun m => B4Program.value (getVal m.mem (L.addr x))).getD 0
    | none => (s x).toInt
  -- the array `x` of each machine whose process may assign it
  let copies : ℕ → List (List ℤ) := fun x => match L.arrayAt x with
    | some (a₀, cap) => (w.ms.zip bp.procs).filterMap fun (m, p) =>
        if (p.writes bp.writesLook).contains x then
          some ((List.range cap).map fun j => B4Program.value (getVal m.mem (a₀ + 4 * j)))
        else none
    | none => []
  -- with the items it assigned, when there is more than one such machine
  let marks : ℕ → Option (List (List ℤ)) := fun x => (bp.names.idxOf? (markName (name x))).map copies
  let cells : ℕ → List ℤ := fun x => match copies x, marks x with
    | [], _ => (s x).toList.map Value.b4Int
    | l :: _, none => l
    | l :: ls, some ms => l.zipIdx.map fun (v, j) =>
        (((l :: ls).zip ms).findSome? fun (l, m) => if m.getD j 0 == 1 then l[j]? else none).getD v
  -- an item that two of them assigned; a machine that stopped at a bad index is told first
  let clash : Option String := if st == .fault then none else L.arrays.findSome? fun (x, cap) =>
    (marks x).bind fun ms =>
      ((List.range cap).find? fun j => (ms.filter fun m => m.getD j 0 == 1).length > 1).map fun j =>
        let item : List ℕ := match cols.lookup x with
          | some c => [j / c, j % c]
          | none => [j]
        itemName bp.names x (.list (item.map fun (k : ℕ) => Value.int k))
  let isArr := fun k => L.arrays.any (·.1 == k)
  .ok ⟨st, (w.ms.map fun m => (getClk m).toNat).foldl max 0,
    (bp.names.zipIdx.filter fun (n, k) => !n.startsWith "#" && !bp.chans.any (·.2.1 == k) &&
      !isArr k).map fun (n, k) => (n, value k),
    bp.chans.zipIdx.map fun ((n, _, _), c) =>
      (n, (w.chans c).map fun (v, t) => (B4Program.value v, t.toNat)),
    (bp.names.zipIdx.filter fun (n, k) => !n.startsWith "#" && isArr k).map
      fun (n, k) => (n, cells k),
    cols.map (fun (x, c) => (bp.names.getD x "?", c)), reals.map (bp.names.getD · "?"), clash⟩

/-- Parse and run on b4. -/
def b4Outcome (names : List String) (ts : Toks) (s : St) (fuel : ℕ) (seed : ℕ := 1) :
    Except String B4Outcome := do
  (← parseB4 names ts).run s fuel seed

/-- Whether the arrays a run on b4 shows are the lists `look` gives. -/
def B4Outcome.arraysAre (b : B4Outcome) (look : String → Option Value) : Bool :=
  b.arrays.all fun (n, l) => (look n).any fun v => l == v.toList.flatMap fun
    | .list r => r.map Value.b4Int
    | w => [w.b4Int]

/-- Whether a run on b4 shows what the network machine computed. -/
def B4Outcome.agrees (b : B4Outcome) (o : NetOutcome) : Bool :=
  b.clash.isNone &&
  (match o.status, b.status with
    | .done, .halted => b.time == o.time.toNat && o.time != ⊤
    | .deadlock, .deadlock => true
    | _, _ => false) &&
  b.vars == (o.vars.filter fun (n, _) => !b.arrays.any (·.1 == n)).map
    (fun (n, v) => (n, v.b4Int)) &&
  b.arraysAre (fun n => o.vars.lookup n) &&
  b.scripts == o.scripts.map (fun (n, l) => (n, l.map fun (v, t) => (v.b4Int, t.toNat)))

/-- Whether a run on b4 agrees with what `netOutcome` gives for the same program, as far
as the two can be compared: one that ran out of fuel cannot. Both find that two
processes assigned one item, or neither does. -/
def B4Outcome.agreesNet (b : B4Outcome) (r : Except String NetOutcome) : Bool :=
  b.status == .running || match r with
    | .ok n => n.status == .running || b.agrees n
    | .error e => b.clash.isSome || !e.startsWith "both processes of a || assign "

/-- Whether a run of a single program on b4 shows what the interpreter computed. -/
def B4Outcome.agreesWith (b : B4Outcome) (names : List String) (s : St) : Bool :=
  b.status == .halted &&
    b.vars == (names.zipIdx.filter fun (n, _) => !n.startsWith "#" && !b.arrays.any (·.1 == n)).map
      (fun (n, k) => (n, (s k).b4Int)) &&
    b.arraysAre fun n => (names.idxOf? n).map s

namespace Demo

#eval b4Outcome ["n"] sumToToks (fun x => if x = 0 then .int 10 else .int 0) 10000
#eval b4Outcome [] sendRecvToks init 1000
#eval b4Outcome [] bufferToks init 1000
#eval b4Outcome [] pipelineToks init 1000
#eval b4Outcome [] deadlockToks init 1000
#eval b4Outcome ["n", "x"] exitLoopToks (fun x => if x = 0 then .int 5 else .int 0) 10000
#eval b4Outcome [] deepExitToks init 100000
#eval b4Outcome ["n"] forLoopToks (fun x => if x = 0 then .int 10 else .int 0) 100000
#eval b4Outcome ["x", "y"] gcdToks (fun x => if x = 0 then .int 12 else if x = 1 then .int 18 else .int 0) 100000
#eval b4Outcome ["x", "y"] swapToks (fun x => if x = 0 then .int 1 else if x = 1 then .int 2 else .int 0) 1000

/-! #### `floor` and `log` on b4 -/

/-- Whether b4 computes what the interpreter does, with the integer `k` in `y`. -/
private def sameOnB4 (src : String) (k : ℤ) : Bool :=
  let st := initWith [(0, .int k)]
  match tokenize (src.length + 1) src.toList with
  | .error _ => false
  | .ok ts =>
    match (parseToksWith ["y"] ts true), b4Outcome ["y"] ts st 100000 with
    | .ok prog, .ok b => (prog.run 100 st).any (b.agreesWith prog.names ·)
    | _, _ => false

/-- The message of the b4 compiler for a program it does not take. -/
private def b4Error (src : String) (y : Value := .int 8) : String :=
  match tokenize (src.length + 1) src.toList with
  | .error e => e
  | .ok ts => match b4Outcome ["y"] ts (initWith [(0, y)]) 100000 with
    | .error e => e
    | .ok _ => ""

-- At each power of two and beside it, to the ends of 32 bits, and where there is no logarithm.
#guard ((List.range 31).flatMap fun i => [2 ^ i - 1, 2 ^ i, 2 ^ i + 1]).all fun n =>
  sameOnB4 "a:= floor (log y)" (n : ℕ)
#guard [0, -1, -8, 2 ^ 31 - 1, -2 ^ 31].all (sameOnB4 "a:= floor (log y)")
#guard sameOnB4 "a:= floor y + floor (y div 3)" (-7)
-- In a condition, in an index, and in a loop. An index in it is checked, once.
#guard sameOnB4 "A:= [5; 6; 7; 8]. a:= A (floor (log y)). b:= 3 ≤ floor (log (A 3))" 8
#guard sameOnB4 "while floor (log y) > 2 do y:= y div 2. t:= t+1 od" 1000

#guard (tokenize 100 "a:= floor (log (A y))".toList).toOption.any fun ts =>
  let run := fun k => b4Outcome ["y", "A"] ts (initWith [(0, .int k), (1, .list [.int 3, .int 9])]) 1000
  (run 1).toOption.any (fun b => b.status == .halted && b.vars == [("y", 1), ("a", 3)]) &&
    (run 2).toOption.any (·.status == .fault)

-- On b4 numbers are rounded, and are checked against the interpreters' rounded reading:
-- a third is not exact there, and a tenth ten times over is not `1`.
#guard ["a:= 1/3. b:= 1.5 × a", "a:= y/3. t:= a × 3", "while t < 10 do a:= a + 0.1. t:= t+1 od"].all
  fun src => sameOnB4 src 8
#guard ((tokenize 100 "a:= 1/3".toList).toOption.bind fun ts =>
  (b4Outcome [] ts init 100).toOption.map (·.vars)) = some [("a", 0x3EAAAAAB)]

-- What b4 cannot do it names: a logarithm that is not rounded, and the floor of a real.
#guard ((b4Error "a:= log y").splitOn "takes log only as floor (log e)").length = 2
#guard ((b4Error "a:= y ≤ log y").splitOn "takes log only as floor (log e)").length = 2
#guard ["a:= floor (y/2)", "a:= floor (log (y/2))", "a:= 1 + floor 2.5"].all fun src =>
  ((b4Error src).splitOn "only of an integer e").length = 2
#guard ((b4Error "a:= floor (log y)" (.real 0x41000000)).splitOn "only of an integer e").length = 2
#guard ((b4Error "a:= floor y" (.bool true)).splitOn "only of an integer e").length = 2
-- So it does for a binary, whose word is `-1`, and a list: as a literal or a comparison,
-- through variables, a loop, a scope, a parameter, an array, a message or `√c`.
#guard ["a:= floor true", "a:= floor (y > 1)", "a:= floor (¬(y = 1))", "a:= floor (log (y > 1))",
    "a:= floor (if y > 1 then y else false fi)", "p:= y > 1. q:= p. a:= floor q",
    "while y > 1 do a:= floor p. p:= q. q:= y > 2. y:= y-1 od",
    "new p := y > 1 in a:= floor p end", "P(p) ⇐ a:= floor p\nP(y > 1)",
    "A:= [0; 0]. A 1:= y > 1. a:= floor (A 0)", "A:= [1; 2]. a:= floor A", "A:= [1; 2]. B:= A. a:= floor B",
    "(c! 2.5) || (c?. a:= floor c)", "(c! y > 1) || (c?. a:= floor (log c))",
    "(c! y > 1) || (c?. d! c) || (d?. a:= floor d)", "(c! 1) || (a:= floor √c. c?)"].all fun src =>
  ((b4Error src).splitOn "only of an integer e").length = 2
-- Items also move without a store: by a copy, a chain of copies, a copy in a loop before
-- the binary is stored, or a copy of rows. A row of a two-dimensional array is a list.
#guard ["A:= [true]. B:= A. a:= floor (B 0)", "A:= [y > 1]. B:= A. C:= B. a:= floor (log (C 0))",
    "A:= [1.5]. B:= A. a:= floor (B 0)", "A:= [true]. B:= A. x:= B 0. a:= floor x",
    "A:= [0]. B:= [0]. while y > 0 do a:= floor (B 0). B:= A. A 0:= y > 1. y:= y-1 od",
    "A:= [[true; true]]. B:= [[0; 0]]. B:= A. a:= floor (B 0 0)", "A:= [[1; 2]; [3; 4]]. A 0 1:= y > 1. a:= floor (A 1 1)",
    "A:= [[1; 2]; [3; 4]]. a:= floor (A 1)", "A:= [[1; 2]; [3; 4]]. x:= A 1. a:= floor x",
    "A:= [[1; 2]; [3; 4]]. C:= [0]. C 0:= A 1. a:= floor (log (C 0))"].all fun src =>
  ((b4Error src).splitOn "only of an integer e").length = 2
#guard ["A:= [y; 2]. B:= A. C:= B. a:= floor (C 0) + floor (log (C 1))",
    "A:= [[y; 2]; [3; 4]]. B:= [[0; 0]; [0; 0]]. B:= A. a:= floor (B 0 0) + floor (log (A 1 1))",
    "A:= [true]. B:= [y]. A:= B. a:= y"].all (sameOnB4 · 8)
-- An integer that comes the same ways is taken.
#guard ["p:= y. q:= p. a:= floor q", "P(p) ⇐ a:= floor p\nP(y+1)", "A:= [0; 0]. A 1:= y. a:= floor (A 1) + #A",
    "p:= y > 1. a:= floor (if p then y else 0 fi)", "x:= y/2. a:= floor (y div 2)",
    "(c! y) || (c?. a:= floor c)", "(c! y > 1) || (c?. a:= floor (log y))"].all fun src => b4Error src = ""

/-! #### Items of one array in two processes -/

/-- Programs whose processes assign items of `A`, each process with its own store: the
name, whether `--net` is given, the first `A`, the source, and the final variables or
the error, on the network machine and on b4 alike. -/
def networkItemTests : List (String × Bool × Value × String × Except String (List (String × Value))) :=
  let ints : List ℤ → Value := fun l => .list (l.map Value.int)
  let zeros := ints [0, 0, 0]
  let both : String → Except String (List (String × Value)) := fun w => .error s!"both processes of a || assign {w}"
  [("items, --net", true, zeros, "A 0:= 7 || A 1:= 9", .ok [("A", ints [7, 9, 0])]),
   ("items, channels", false, zeros, "(A 0:= 7. c! A 0) || (c?. A 1:= c+1. x:= A 0)",
     .ok [("A", ints [7, 8, 0]), ("x", .int 0)]),
   ("items, own copies", true, ints [1, 2, 3], "(A 0:= 7. x:= A 1) || (A 1:= 9. y:= A 0. z:= A 1)",
     .ok [("A", ints [7, 9, 3]), ("x", .int 2), ("y", .int 1), ("z", .int 9)]),
   ("items, three processes", true, zeros, "A 2:= 1 || A 0:= 2 || A 1:= 3", .ok [("A", ints [2, 3, 1])]),
   ("items, computed indices", true, zeros, "(i:= 0. while i < 2 do A i:= i+5. i:= i+1 od) || (j:= 2. A j:= 4)",
     .ok [("A", ints [5, 6, 4]), ("i", .int 2), ("j", .int 2)]),
   ("items, calls", true, zeros, "L ⇐ A 0:= 7\nR ⇐ A 1:= 9. A 2:= 8\nL || R", .ok [("A", ints [7, 9, 8])]),
   ("items, two dimensions", true, .list [ints [0, 0], ints [0, 0]], "A 0 1:= 7 || A 1 1:= 9",
     .ok [("A", .list [ints [0, 7], ints [0, 9]])]),
   ("items, one not reached", true, zeros, "if A 0 = 0 then A 1:= 5 else A 2:= 5 fi || A 2:= 6",
     .ok [("A", ints [0, 5, 6])]),
   ("items, whole array on one side", true, zeros, "ok || (A:= [1;2;3]. A 1:= 9)", .ok [("A", ints [1, 9, 3])]),
   -- Assigning the value an item had is still assigning it.
   ("items, old value", true, zeros, "A 0:= 0 || A 1:= 9", .ok [("A", ints [0, 9, 0])]),
   ("one item", true, zeros, "A 1:= 7 || A 1:= 9", both "A 1"),
   ("one item, one value", true, zeros, "A 1:= 0 || A 1:= 9", both "A 1"),
   ("one item, channels", false, zeros, "(A 1:= 7. c! 1) || (c?. A c:= 9)", both "A 1"),
   ("one item, first and third", true, zeros, "A 2:= 1 || A 0:= 2 || A 2:= 3", both "A 2"),
   ("one item, two dimensions", true, .list [ints [0, 0], ints [0, 0]], "A 1 0:= 7 || A 1 0:= 9", both "A 1 0"),
   ("an item and the whole array", true, zeros, "A:= [1;2;3] || A 1:= 9", both "A 1"),
   ("the whole array twice", true, zeros, "A:= [1;2;3] || A:= [4;5;6]", both "A"),
   ("a variable beside items", true, zeros, "(A 0:= 1. x:= 1) || (A 1:= 2. x:= 2)", both "x")]

/-- Whether the network machine and b4 give what a test of `networkItemTests` says. -/
def networkItemsAre : String × Bool × Value × String × Except String (List (String × Value)) → Bool
  | (_, net, a, src, want) =>
    match readToks src with
    | .error _ => false
    | .ok ts =>
      let start := initWith [(0, a)]
      match netOutcome net ["A"] ts start 1000 1000 true, b4Outcome ["A"] ts start 100000, want with
      | .ok n, .ok b, .ok vars => n.status == .done && n.vars == vars && b.agrees n
      -- b4 finds a clash when the machines have run, and other errors before
      | .error e, .ok b, .error m => e == m && b.clash.any fun i => m == s!"both processes of a || assign {i}"
      | .error e, .error e', .error m => e == m && e' == m
      | _, _, _ => false

#guard networkItemTests.all networkItemsAre

-- A value that leaves 32 bits can make only one of the two find a clash: they then disagree.
#guard [("A 1:= 1 || A 1:= 2", true), ("A 0:= 1 || A 1:= 2", true),
    ("(i:= 65536 * 65536. if i = 0 then A 1:= 1 else A 0:= 1 fi) || A 1:= 2", false),
    ("(i:= 65536 * 65536. if i = 0 then A 0:= 1 else A 1:= 1 fi) || A 1:= 2", false)].all fun (src, want) =>
  let start := initWith [(0, .list [.int 0, .int 0])]
  (readToks src).toOption.any fun ts => (b4Outcome ["A"] ts start 1000).toOption.any fun b =>
    b.agreesNet (netOutcome true ["A"] ts start 100 100 true) == want

-- A machine that stops at an index outside its array has not assigned that item.
#guard (readToks "A 5:= 1 || A 5:= 2").toOption.any fun ts =>
  (b4Outcome ["A"] ts (initWith [(0, .list [.int 0])]) 1000).toOption.any fun b =>
    b.status == .fault && b.clash.isNone

-- A `||` inside a process may not assign items of one array on both sides.
#guard (readToks "x:= 1 || (ok. (A 0:= 7 || A 1:= 9))").toOption.any fun ts =>
  match netOutcome true ["A"] ts (initWith [(0, .list [.int 0, .int 0])]) 100 100 with
  | .error e => e == "both processes of a || assign A"
  | .ok _ => false

end Demo

end Aptop.ProgramTheory.Interpreter.Lang
