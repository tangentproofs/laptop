import Aptop.ProgramTheory.InterpreterLangSyntax

/-!
# Open actions, and a trace of them

Hehner leaves two actions of the dining philosophers open (Section 8.1.2): `think i` does
not use any chopstick, and `eat i` uses chopsticks `i` and `i⊕1`. The language writes such
an action `eat(i) ⇐ open uses (chopstick i, chopstick((i+1) mod 5))`, with `assigns (...)`
for the variables it may change. It has no body, so its poststate is not determined: a
run takes the one where nothing changes (`touch_eq`).

`Timed.runTraced` is `Timed.runTFast`, and also lists the open actions as they happen, each
with its start time. It reaches the same final state (`runTraced_eq`), so `interp --trace`
prints a trace of the run that `interp --timed` does.
-/

namespace Aptop.ProgramTheory.Interpreter

/-! ### An open action changes nothing -/

namespace Lang

/-- Putting back the item at a path changes nothing. -/
theorem Value.update_index_self : ∀ (is : List ℤ) (v : Value),
    v.update is (is.foldl Value.index v) = v := by
  intro is
  induction is with
  | nil => intro v; simp
  | cons i is ih =>
    intro v
    cases v with
    | list vs =>
      simp only [Value.update, List.foldl_cons]
      split_ifs with h
      · have hi : (Value.list vs).index i = vs.getD i.toNat default := by
          simp [Value.index, h.1]
        rw [hi, ih]
        congr 1
        simp [List.getD_eq_getElem?_getD, h.2]
      · rfl
    | _ => rfl

theorem itemExp_eval (v : ℕ × List Exp) (s : St) :
    (itemExp v).eval s = (v.2.map fun i => (i.eval s).toInt).foldl Value.index (s v.1) := by
  obtain ⟨x, idx⟩ := v
  suffices h : ∀ (idx : List Exp) (a : Exp), (idx.foldl Exp.index a).eval s =
      (idx.map fun i => (i.eval s).toInt).foldl Value.index (a.eval s) from h idx (.var x)
  intro idx
  induction idx with
  | nil => intro a; rfl
  | cons i is ih => intro a; simp [ih, Exp.eval]

/-- `v:= v`, for a variable or an item, assigns the variable the value it has. -/
theorem storeAt_itemExp (v : ℕ × List Exp) :
    (storeAt v.1 v.2 (itemExp v)).p = .assign v.1 fun s => s v.1 := by
  have h : assignIdx v.1 v.2 (itemExp v) = .assign v.1 fun s => s v.1 := by
    unfold assignIdx
    congr 1
    funext s
    rw [itemExp_eval, Value.update_index_self]
  have h₀ : assignIdx v.1 [] (itemExp v) = Lang.assign v.1 (itemExp v) := by
    simp [assignIdx, Lang.assign]
  rw [← h]
  unfold storeAt
  split
  · rename_i e; rw [e, h₀]; rfl
  · rename_i i e
    rw [e]
    split <;> rfl
  · rename_i i j e; rw [e]; rfl
  · rfl

/-- **An open action changes nothing in a run**: what stands for it is `ok`, which is one
of the results that its text permits. (With a shared array, the hidden list of assigned
items grows; `sharePar`.) -/
theorem touch_eq [Defs ℕ Value] (st : PS) (hs : st.shared = []) (vs : List (ℕ × List Exp))
    (s s' : St) : denote (st.touch vs).p s s' ↔ s' = s := by
  have one : ∀ v : ℕ × List Exp, (st.listing [v.1] v.2 (storeAt v.1 v.2 (itemExp v))).p =
      .assign v.1 fun s => s v.1 := by
    intro v
    simp [PS.listing, hs, storeAt_itemExp]
  have self : ∀ v : ℕ × List Exp, ∀ s s' : St,
      denote (.assign v.1 fun s : St => s v.1) s s' ↔ s' = s := by
    intro v s s'
    simp [denote, Spec.assign, Function.update_eq_self]
  induction vs generalizing s s' with
  | nil => simp [PS.touch, PB.ok, PB.of, Spec.ok]
  | cons v vs ih =>
    cases vs with
    | nil => rw [PS.touch, one]; exact self v s s'
    | cons w vs =>
      have e : (st.touch (v :: w :: vs)).p =
          .seq (st.listing [v.1] v.2 (storeAt v.1 v.2 (itemExp v))).p (st.touch (w :: vs)).p := rfl
      rw [e]
      simp only [denote, Spec.seq, one, self, ih, exists_eq_left]

end Lang

/-! ### The traced run -/

namespace Timed

universe v

variable {Val : Type v} [Inhabited Val] [Defs ℕ Val] {α : Type}

/-- `runTFast`, with the calls that `seen` picks out, each at its start time. A call at
time `∞` is not listed: it never happens. The calls of two concurrent processes are
merged by time, and at equal times the first process's come first. -/
def runTraced (seen : ℕ → Array Val → Option α) :
    ℕ → Prog ℕ Val → Array Val × ℕ∞ → Option ((Array Val × ℕ∞) × List (ℕ∞ × α))
  | 0, _, _ => none
  | _ + 1, .ok, st => some (st, [])
  | _ + 1, .assign x e, st => some ((store st.1 x (e (toFun st.1)), st.2), [])
  | n + 1, .seq p q, st => (runTraced seen n p st).bind fun a =>
      (runTraced seen n q a.1).map fun b => (b.1, a.2 ++ b.2)
  | n + 1, .cond b p q, st =>
      if b (toFun st.1) then runTraced seen n p st else runTraced seen n q st
  | n + 1, .whileDo b p, st =>
      if b (toFun st.1) then (runTraced seen n p st).bind fun a =>
        (runTraced seen n (.whileDo b p) a.1).map fun b => (b.1, a.2 ++ b.2)
      else some (st, [])
  | n + 1, .newLocal x e p, st =>
      (runTraced seen n p (store st.1 x (e (toFun st.1)), st.2)).map
        fun u => ((store u.1.1 x (toFun st.1 x), u.1.2), u.2)
  | _ + 1, .assignAt x e, st => some ((store st.1 (x (toFun st.1)) (e (toFun st.1)), st.2), [])
  | _ + 1, .ensure b, st => if b (toFun st.1) then some (st, []) else none
  | n + 1, .or p _, st => runTraced seen n p st
  | _ + 1, .tick, st => some ((st.1, st.2 + 1), [])
  | _ + 1, .assert b, st => if b (toFun st.1) then some (st, []) else some ((st.1, ⊤), [])
  | n + 1, .call k, st => (runTraced seen n (Defs.body k) st).map fun a =>
      (a.1, (if st.2 = ⊤ then [] else ((seen k st.1).map (st.2, ·)).toList) ++ a.2)
  | n + 1, .par own p q, st =>
      (runTraced seen n p st).bind fun a => (runTraced seen n q st).map fun b =>
        ((mergeArr own a.1.1 b.1.1, max a.1.2 b.1.2),
          a.2.merge b.2 fun x y => decide (x.1 ≤ y.1))
  | n + 1, .prob r p q, st =>
      if 0 < r (toFun st.1) then runTraced seen n p st else runTraced seen n q st

/-- **A traced run is the run**: it reaches a state exactly when `runTFast` does, and the
same one, at the same time. -/
theorem runTraced_eq (seen : ℕ → Array Val → Option α) :
    ∀ (f : ℕ) (p : Prog ℕ Val) (st : Array Val × ℕ∞),
      (runTraced seen f p st).map (·.1) = runTFast f p st := by
  intro f
  induction f with
  | zero => intro p st; cases p <;> rfl
  | succ n ih =>
    intro p st
    cases p with
    | ok | assign | assignAt | tick => rfl
    | seq p q =>
      simp only [runTraced, runTFast]
      rw [← ih p st]
      cases runTraced seen n p st with
      | none => rfl
      | some a => simp [← ih q a.1, Function.comp_def]
    | cond b p q =>
      simp only [runTraced, runTFast]
      split_ifs
      · exact ih p st
      · exact ih q st
    | whileDo b p =>
      simp only [runTraced, runTFast]
      split_ifs
      · rw [← ih p st]
        cases runTraced seen n p st with
        | none => rfl
        | some a => simp [← ih _ a.1, Function.comp_def]
      · rfl
    | newLocal x e p =>
      simp only [runTraced, runTFast]
      rw [← ih p _]
      simp [Function.comp_def]
    | ensure b | assert b =>
      simp only [runTraced, runTFast]
      split_ifs <;> rfl
    | or p q => exact ih p st
    | call k =>
      simp only [runTraced, runTFast]
      rw [← ih _ st]
      simp [Function.comp_def]
    | par own p q =>
      simp only [runTraced, runTFast]
      rw [← ih p st, ← ih q st]
      cases runTraced seen n p st with
      | none => rfl
      | some a => simp [Function.comp_def]
    | prob r p q =>
      simp only [runTraced, runTFast]
      split_ifs
      · exact ih p st
      · exact ih q st

end Timed

namespace Lang

/-! ### What the trace says of an action -/

/-- A value as an argument or an index: in parentheses when it begins with a sign. -/
def Value.renderAtom (v : Value) : String :=
  let r := v.render
  if r.startsWith "-" then s!"({r})" else r

/-- An item, with the values of its indices: `chopstick 1`. -/
def renderItem (names : List String) (s : St) (v : ℕ × List Exp) : String :=
  " ".intercalate (names.getD v.1 "?" :: v.2.map fun i => (i.eval s).renderAtom)

/-- An action as it happens in a state: its name and arguments, the items it uses with
their values, and the items it may assign. -/
def Action.render (names procs : List String) (s : St) (a : Action) : String :=
  let args := if a.params.isEmpty then "" else
    s!"({", ".intercalate (a.params.map fun p => (s p).render)})"
  let uses := if a.uses.isEmpty then "" else
    s!" uses {", ".intercalate (a.uses.map fun v =>
      s!"{renderItem names s v} = {((itemExp v).eval s).render}")}"
  let sets := if a.assigns.isEmpty then "" else
    s!" assigns {", ".intercalate (a.assigns.map (renderItem names s))}"
  s!"{procs.getD a.proc "?"}{args}{uses}{sets}"

/-- Run a program once on the clock, and list its open actions as they happen. -/
def Program.runTraced (prog : Program) (actions : List Action) (fuel : ℕ)
    (st : Array Value × ℕ∞) : Option ((Array Value × ℕ∞) × List (ℕ∞ × String)) :=
  letI := prog.env
  Timed.runTraced (fun k a => (actions.find? (·.proc == k)).map
    (Action.render prog.names prog.procs (toFun a))) fuel prog.main st

/-- It reaches what `Program.runTFast` reaches. -/
theorem Program.runTraced_eq (prog : Program) (actions : List Action) (fuel : ℕ)
    (st : Array Value × ℕ∞) :
    (prog.runTraced actions fuel st).map (·.1) = prog.runTFast fuel st :=
  letI := prog.env
  Timed.runTraced_eq _ fuel prog.main st

/-! ### Hehner's two open actions -/

/-- The trace of a program text, and its time, for the values `s` of the variables `names`. -/
def traceOf (names : List String) (s : Array Value) (src : String) : Except String (List String) := do
  let ts ← readToks src
  let prog ← parseToksWith names ts
  match prog.runTraced (← actionsOf names ts) 100 (s, 0) with
  | some ((_, t), events) => .ok (events.map (fun (t, a) => s!"{Timed.renderTime t}: {a}") ++
      [s!"time = {Timed.renderTime t}"])
  | none => .error "no poststate"

/-- The dining philosophers (Section 8.1.2), with `think` and `eat` left open. -/
def Demo.openDiningSrc : String :=
"up(i)    ⇐ chopstick i:= ⊤. tick
down(i)  ⇐ chopstick i:= ⊥. tick
think(i) ⇐ open. tick
eat(i)   ⇐ open uses (chopstick i, chopstick((i+1) mod 5)). tick
P(i)     ⇐ think(i). up(i). up((i+1) mod 5). eat(i). down(i). down((i+1) mod 5)
"

-- Philosophers 0 and 2 at once: each eats with both of its chopsticks.
#guard [traceOf ["chopstick"] #[.list (List.replicate 5 (.bool false))]
    (Demo.openDiningSrc ++ "P(0) || P(2)")] ==
  [.ok ["0: think(0)", "0: think(2)", "3: eat(0) uses chopstick 0 = ⊤, chopstick 1 = ⊤",
    "3: eat(2) uses chopstick 2 = ⊤, chopstick 3 = ⊤", "time = 6"]]

-- Two processes may not both do an action that assigns one variable, and a program that
-- uses `open` as a name keeps it.
#guard ["a ⇐ open assigns (y)  a || a", "open:= 2. x:= open. ensure x = 2"].map (traceOf [] #[]) ==
  [.error "both processes of a || assign y", .ok ["time = 0"]]

end Lang

end Aptop.ProgramTheory.Interpreter
