import Aptop.ProgramTheory.InterpreterLangSyntax

/-!
# Testing a run against its specifications

A refinement `z′ = z×x^y ⇐ ...` says that every result of its program satisfies
`z′ = z×x^y`. This module tests that on a run, for `interp --check`. It is a test
of the calls that a run makes, and no proof of the refinement.

`Program.checked` puts the test in the program. The program `B` that refines the
specification `S` becomes

    new pre := [the prestate's variables] in B. test end

where `test` computes `S`, its plain names read from `pre` and its primed names
from the state then. The first call that does not satisfy its specification is kept
in the hidden variable `#unmet`, and the run goes on. The program also counts the fuel
that it would have without the tests, and stops where that ends (`instrument`), so the
runs that are tested are the runs that `interp` shows. So the result is a program
like any other, and each interpreter runs it.
-/

namespace Aptop.ProgramTheory.Interpreter.Lang

open Aptop.ProgramTheory.Interpreter.Demo (Tok Toks)

/-- A specification that a run can test. -/
structure SpecTest where
  /-- Which specification it is. -/
  proc : ℕ
  /-- What it says, over the program's variables and `finals`. -/
  exp : Exp
  /-- How many variables the program has: `exp` has the final values after them. -/
  size : ℕ
  /-- The variables whose final values it uses: number `size + i` is `finals[i]` primed. -/
  finals : List ℕ
  /-- The variables whose initial values it uses. -/
  initials : List ℕ

/-- The variables of an expression. -/
def Exp.vars : Exp → List ℕ
  | .lit _ | .nil => []
  | .var x => [x]
  | .un _ a => a.vars
  | .bin _ a b | .cons a b | .index a b => a.vars ++ b.vars
  | .cond c a b => c.vars ++ a.vars ++ b.vars

/-- The value of the specification for a prestate and a poststate. -/
def SpecTest.holds (c : SpecTest) (s s' : St) : Bool :=
  c.exp.test fun x => if x < c.size then s x else s' (c.finals.getD (x - c.size) 0)

/-- The specifications in a token list. -/
def specTexts (ts : Toks) : List String :=
  (ts.filterMap fun | .spec w => some w | _ => none).eraseDups

/-- The test of specification `k`, whose text is `text`, or why a run cannot test it.
Each name must be a variable that the program uses or that the command line sets
(`names`): any other would silently be `0`. `parity` says which of `even` and `odd`
are operators in the program, and `modulus` is that of `⊕`. -/
def specTest (names procs chans parity : List String) (modulus : Option ℕ) (k : ℕ) (text : String) : Except String SpecTest := do
  let ts ← tokenize (text.length + 1) text.toList
  for (t, next) in ts.zip (ts.tail.map some ++ [none]) do
    if let .word w := t then
      if parity.contains w && (next.map (startsOperand procs)).getD false then continue
      let w := if isPrimed w then (w.dropEnd 1).toString else w
      if isKeyword w then continue
      if procs.contains w then throw s!"'{w}' is a specification"
      if chans.contains w then throw s!"'{w}' is a channel"
      if !names.contains w then throw s!"the program has no variable '{w}'"
  let (e, st) ← parseExp (8 * ts.length + 32) ⟨ts, names, [], [], [], [], false, [], [], [], parity, false, modulus⟩
  let finals := (st.names.drop names.length).map fun w => names.idxOf (w.dropEnd 1).toString
  .ok ⟨k, e, names.length, finals, (e.vars.filter (· < names.length)).eraseDups⟩

/-- Every refined specification of a program as a test, and those that cannot be
tested, each with the reason. -/
def specTests (prog : Program) (chans : List String) (ts : Toks) :
    List SpecTest × List (String × String) :=
  (specTexts ts).foldl (fun (good, bad) w =>
    match specTest prog.names prog.procs chans (parityOps prog.names prog.procs ts)
        ((parseModulus ts).toOption.bind (·.1)) (prog.procs.idxOf w) w with
    | .ok c => (good ++ [c], bad)
    | .error e => (good, bad ++ [(w, e)])) ([], [])

/-- Whether there is fuel in the variable `left`. -/
def hasFuel (left : ℕ) (s : St) : Bool := decide (0 < (s left).toInt)

/-- One less than the fuel in the variable `left`. -/
def lessFuel (left : ℕ) (s : St) : Value := .int ((s left).toInt - 1)

/-- `p`, if there is fuel; its parts have one less. -/
def withFuel (left : ℕ) (p : P) : P :=
  .cond (hasFuel left) (.newLocal left (lessFuel left) p) (.ensure fun _ => false)

/-- `p`, with the fuel that the plain run of `p` would have in the variable `left`. It
fails where that is used up, so it reaches the states that `p` reaches within that
fuel, by the same choices, and no others: the tests cost the program nothing.

After it, the first failure of either process of a `||` is in `unmet`. Each process
has its own `unmet`, so the second one hands its own over in `other`. -/
def instrument (unmet other left : ℕ) : P → P
  | .seq p q => withFuel left (.seq (instrument unmet other left p) (instrument unmet other left q))
  | .cond b p q =>
    withFuel left (.cond b (instrument unmet other left p) (instrument unmet other left q))
  | .or p q => withFuel left (.or (instrument unmet other left p) (instrument unmet other left q))
  | .prob r p q =>
    withFuel left (.prob r (instrument unmet other left p) (instrument unmet other left q))
  | .newLocal x e p => withFuel left (.newLocal x e (instrument unmet other left p))
  | .call k => withFuel left (.call k)
  -- each round has one less than the round before
  | .whileDo b p => .newLocal left (· left)
      (.seq (.whileDo (fun s => hasFuel left s && b s)
          (.seq (.assign left (lessFuel left)) (instrument unmet other left p)))
        (.ensure (hasFuel left)))
  | .par own p q => withFuel left
      (.seq (.par (fun x => x == unmet || (x != other && own x)) (instrument unmet other left p)
          (.seq (instrument unmet other left q) (.assign other (· unmet))))
        (.assign unmet fun s => if (s unmet).toList.isEmpty then s other else s unmet))
  | p => .cond (hasFuel left) p (.ensure fun _ => false)

/-- The program `b` of a specification, with its test. A failure is kept as the
number of the specification, the initial values and the final values. -/
def SpecTest.wrap (c : SpecTest) (unmet pre : ℕ) (b : P) : P :=
  let before (s : St) : St := fun x => (s pre).toList.getD (c.initials.idxOf x) default
  .newLocal pre (fun s => .list (c.initials.map s)) (.seq b (.assign unmet fun s =>
    if (s unmet).toList.isEmpty && !c.holds (before s) s then
      .list [.int c.proc, .list (c.initials.map (before s)), .list (c.finals.map s)]
    else s unmet))

/-- The program with the tests in it, for a run with the fuel `fuel`. -/
def Program.checked (prog : Program) (tests : List SpecTest) (fuel : ℕ) : Program :=
  let n := prog.names.length
  let inst := instrument n (n + 1) (n + 3)
  { prog with
    main := .newLocal (n + 3) (fun _ => .int fuel) (inst prog.main)
    defs := prog.defs.map fun (k, b) => (k, match tests.find? (·.proc == k) with
      | some c => c.wrap n (n + 2) (inst b)
      | none => inst b)
    names := prog.names ++ ["#unmet", "#unmet.other", "#unmet.pre", "#fuel"] }

/-- The fuel to run `Program.checked` with. One level of the program becomes at most
five: the test of the fuel, its scope, the statement, and two more around a `||` or
a call of a tested specification. -/
def checkedFuel (fuel : ℕ) : ℕ := 5 * fuel + 5

/-- The call that did not satisfy its specification, in a state that
`Program.checked` reaches. -/
def unmetIn (prog : Program) (tests : List SpecTest) (s : St) : Option String := do
  match (s prog.names.length).toList with
  | [.int k, .list before, .list after] =>
    let c ← tests.find? (·.proc == k.toNat)
    let show' (mark : String) (xs : List ℕ) (vs : List Value) : List String :=
      (xs.zip vs).map fun (x, v) => s!"{prog.names.getD x "?"}{mark} = {v.render}"
    let values := show' "" c.initials before ++ show' "′" c.finals after
    some (s!"a call of '{prog.procs.getD c.proc "?"}' does not satisfy it" ++
      if values.isEmpty then "" else ": " ++ ", ".intercalate values)
  | _ => none

/-- The test that `Program.checked` adds changes no variable that the program has. -/
theorem SpecTest.wrap_run {c : SpecTest} {unmet pre : ℕ} {b : P} {n : ℕ} {s s' : St} [Defs ℕ Value]
    (h : run (n + 2) (c.wrap unmet pre b) s = some s') :
    ∃ t, run n b (Function.update s pre (.list (c.initials.map s))) = some t ∧
      ∀ x, x ≠ unmet → x ≠ pre → s' x = t x := by
  cases n with
  | zero => simp [SpecTest.wrap, run] at h
  | succ n =>
    simp only [SpecTest.wrap, run_newLocal, run_seq, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨u, ⟨t, ht, hu⟩, rfl⟩ := h
    refine ⟨t, ht, fun x hx hp => ?_⟩
    rw [run_assign, Option.some.injEq] at hu
    subst hu
    rw [Function.update_of_ne hp, Function.update_of_ne hx]

/-! ### Demonstrations -/

namespace Demo

/-- What the tests in a program find, from the initial values `vs`. -/
def failureOf (names : List String) (vs : List (ℕ × Value)) (ts : Toks) : Option String := do
  let prog ← (parseToksWith names ts).toOption
  let (tests, _) := specTests prog [] ts
  unmetIn prog tests (← (prog.checked tests 100).run (checkedFuel 100) (initWith vs))

/-- What the tests find in a source text. -/
def failureIn (src : String) : Option String :=
  (readToks src).toOption.bind (failureOf [] [])

-- Every call of the demonstration satisfies its specification.
#guard failureOf ["x", "y", "z"] [(0, .int 3), (1, .int 4)] specsToks == none
#guard ((parseToks specsToks).map fun p => (specTests p [] specsToks).1.length) matches .ok 3

-- The initial values are those of the call, not of the program or of a call inside.
#guard failureIn "x′ = x+1 ⇐ x:= x+1. y′ = x\ny′ = x ⇐ y:= x+0\n(x:= 4). x′ = x+1. x′ = x+1" == none

-- A refinement that is wrong is found, also in either process of a `||`, and at the call that is wrong.
#guard failureIn "z′ = 1 ⇐ z:= 2" == some "a call of 'z′ = 1' does not satisfy it: z′ = 2"
#guard failureIn "x:= 5. x′ > x. x′ > x\nx′ > x ⇐ if x = 5 then x:= 9 else x:= 0 fi" ==
  some "a call of 'x′ > x' does not satisfy it: x = 9, x′ = 0"
#guard ["z′ = 1 || x′ = 1", "x′ = 1 || z′ = 1", "x′ = 1 || (z′ = 1 || y:= 2)"].all fun main =>
  failureIn (main ++ "\nz′ = 1 ⇐ z:= 2\nx′ = 1 ⇐ x:= 1") ==
    some "a call of 'z′ = 1' does not satisfy it: z′ = 2"

-- A run and its tests have the same exact rationals.
#guard ["1/3", "0.1 + 0.2 + 1/30", "0.3"].map (fun e => failureIn s!"x′ = 1/3 ⇐ x:= {e}") ==
  [none, none, some "a call of 'x′ = 1 / 3' does not satisfy it: x′ = 3/10"]
#guard failureIn "x:= 1/2. x′ = x + 0.5\nx′ = x + 0.5 ⇐ x:= x + 1/4" ==
  some "a call of 'x′ = x + 0.5' does not satisfy it: x = 1/2, x′ = 3/4"

-- The time bound of fast exponentiation, by the logarithm.
#guard ["t+1", "t+9"].map (fun e => failureIn s!"y:= 8. t′ ≤ t + floor (log y)\nt′ ≤ t + floor (log y) ⇐ t:= {e}") ==
  [none, some "a call of 't′ <= t + floor ( log y )' does not satisfy it: t = 0, y = 8, t′ = 9"]

-- `⊕` has the program's modulus.
#guard ["y⊕1", "y+1"].map (fun e => failureIn s!"⊕ mod 5\ny:= 4. x′ = y⊕1\nx′ = y⊕1 ⇐ x:= {e}") ==
  [none, some "a call of 'x′ = y ⊕ 1' does not satisfy it: y = 4, x′ = 5"]

-- `even` and `odd` are operators, or the program's variable, as in the program itself.
#guard ["y:= 4. even y ⇒ z′ = 1", "y:= 3. odd (y+1) ⇒ z′ = 1", "y:= 3. even y ⇒ z′ = 1"].map (fun main =>
    (failureIn (main ++ "\neven y ⇒ z′ = 1 ⇐ z:= 2\nodd (y+1) ⇒ z′ = 1 ⇐ z:= 2")).isSome) ==
  [true, false, false]
#guard ["7", "8"].map (fun k => (failureIn s!"even:= [5; 7]. z′ = even 1\nz′ = even 1 ⇐ z:= {k}").isSome) ==
  [false, true]

/-- Whether a program with the tests in it reaches, with each fuel below `m`, the states
that the program reaches with that fuel, in the same order: by `run`, `runAll`, `runT`,
`runAllT` and `runDist`. -/
def sameRuns (src : String) (m : ℕ) : Bool :=
  match (readToks src).bind fun ts => (parseToks ts).map fun p => (p, (specTests p [] ts).1) with
  | .error _ => false
  | .ok (p, tests) => (List.range m).all fun fuel =>
    let c := p.checked tests fuel
    let big := checkedFuel fuel
    let vars (s : St) : List Value := (List.range p.names.length).map s
    let timed (s : Timed.TState ℕ Value) := (vars s.mem, s.t)
    (p.run fuel init).map vars == (c.run big init).map vars &&
    (p.runAll fuel init).map vars == (c.runAll big init).map vars &&
    ((p.runT fuel ⟨init, 0⟩).map timed == (c.runT big ⟨init, 0⟩).map timed) &&
    ((p.runAllT fuel ⟨init, 0⟩).map timed == (c.runAllT big ⟨init, 0⟩).map timed) &&
    (p.runDist fuel init).map (fun d => (vars d.1, d.2)) == (c.runDist big init).map (fun d => (vars d.1, d.2))

-- The tests change neither the runs nor how far each goes, for every construct.
#guard sameRuns "x′ = 1 ⇐ x:= 1 or (tick. tick. tick. tick. x:= 2)" 12
#guard sameRuns "x′ > x ⇐ x:= x+1. if x < 3 then x′ > x else ok fi" 20
#guard sameRuns "while x < 3 do x′ = x+1 od. while ⊥ do ok od\nx′ = x+1 ⇐ x:= x+1 or (tick. x:= x+2)" 16
#guard sameRuns "x′ = 1 || (y′ = 2 || new z:= 3 in w:= z end)\nx′ = 1 ⇐ tick. x:= 1\ny′ = 2 ⇐ y:= 2 or ok" 16
#guard sameRuns "A:= [0;0]. ((A 0:= 1 or A 1:= 1) || A 0:= 2). x′ = 1\nx′ = 1 ⇐ x:= 1" 60
#guard sameRuns "x:= rand 3. x′ = 1. assert x = 1. ensure y = 0\nx′ = 1 ⇐ if 1/3 then x:= 1 else ok fi" 25
#guard sameRuns "do exit when x = 2. x′ = x+1 od. for i:= 0;..2 do P(i) od\nP(a) ⇐ y:= y+a\nx′ = x+1 ⇐ x:= x+1" 25

-- What a run cannot test: a name that the program does not use would silently be `0`.
#guard ["big y ⇒ z′ = 0 ⇐ z:= 1", "z′ = even ⇐ z:= 1", "z′ = 0 ∧ P ⇐ z:= 1\nP ⇐ ok", "w′ = 0 ⇐ z:= 1"].map (fun src =>
    (readToks src).bind fun ts => (parseToks ts).map fun p => (specTests p [] ts).2.map (·.2)) ==
  [.ok ["the program has no variable 'big'"], .ok ["the program has no variable 'even'"], .ok ["'P' is a specification"],
   .ok ["the program has no variable 'w'"]]

/-- The specifications of a text, as they are read. -/
def specsOf (src : String) : Except String (List String) := (readToks src).map specTexts

-- One specification, however it is spaced or spelled, and with parentheses or a line break.
#guard ["y>0 ⇒ z′=1 ⇐ ok", "y > 0 => z' = 1 <== ok", "(y>0 ⇒ z′ = 1) ⇐ ok", "y>0 ⇒\n  z′ = 1\n  ⇐ ok",
    "ok. y>0 -> z'=1", "if ⊤ then y>0 ⇒ z′=1 else ok fi", "(ok || (y>0 ⇒ z′=1))",
    "((y>0 ⇒ z′ = 1)) ⇐ ok", "P ⇐ x:= y\ny>0 ⇒ z′=1"].all fun src => specsOf src == .ok ["y > 0 => z′ = 1"]

-- It may begin with parentheses or an `if`, and it may have no final value.
#guard specsOf "(y>0) ⇒ z′=1 ⇐ ok" == .ok ["( y > 0 ) => z′ = 1"]
#guard specsOf "if y>0 then 1 else 2 fi = z′ ⇐ ok" == .ok ["if y > 0 then 1 else 2 fi = z′"]
#guard ["x = 0 ⇐ ok", "(x = 0) ⇐ ok", "((x = 0))\n ⇐ ok", "ok. (x = 0)", "P ⇐ y:= x\n(x = 0) ⇐ ok"].all
  fun src => specsOf src == .ok ["x = 0"]
#guard specsOf "(¬(x = 0)) ⇐ ok" == .ok ["¬ ( x = 0 )"]
#guard ["if a then x = 0 else y = 0 fi ⇐ ok", "(if a then x = 0 else y = 0 fi) ⇐ ok"].all fun src =>
  specsOf src == .ok ["if a then x = 0 else y = 0 fi"]
-- An `if` that is called is a specification when its condition has a final value, or when it
-- is refined as a whole; its refinement may come before or after.
#guard ["\nif x′ = 0 then ⊤ else ⊥ fi ⇐ x:= 0", ". y:= 1\nif x' = 0 then true else false fi <== x:= 0", ""].all fun rest =>
  specsOf ("if x′ = 0 then ⊤ else ⊥ fi" ++ rest) == .ok ["if x′ = 0 then ⊤ else ⊥ fi"]
#guard ["if x′ = 0 then ⊤ else ⊥ fi", "(if x′ = 0 then ⊤ else ⊥ fi)", "P ⇐ y:= 1\nif x′ = 0 then ⊤ else ⊥ fi",
    "ok. if x′ = 0 then ⊤ else ⊥ fi. ok", "if y = 0 then if x′ = 0 then ⊤ else ⊥ fi else ok fi",
    "do exit when y = 0. if x′ = 0 then ⊤ else ⊥ fi od"].all fun main =>
  let src := main ++ "\nif x′ = 0 then ⊤ else ⊥ fi ⇐ x:= 0"
  specsOf src == .ok ["if x′ = 0 then ⊤ else ⊥ fi"] && (parseProgram src).toOption.isSome
#guard specsOf "if y=0 then z′=1 else z′=2 fi\nif y=0 then z′=1 else z′=2 fi ⇐ z:= 1" ==
  .ok ["if y = 0 then z′ = 1 else z′ = 2 fi"]
#guard specsOf "if y=0 then z′=1 else z′=2 fi\nif y=1 then z′=1 else z′=2 fi ⇐ z:= 1" ==
  .ok ["z′ = 1", "z′ = 2", "if y = 1 then z′ = 1 else z′ = 2 fi"]
#guard specsOf "(if x′ = 0 then 1 else 2 fi) = y ⇐ ok" == .ok ["( if x′ = 0 then 1 else 2 fi ) = y"]
#guard (readToks "if x′ = 0 then y:= 1 else ok fi").toOption.isNone
#guard failureIn "x:= 5. if x′ = 0 then ⊤ else ⊥ fi\nif x′ = 0 then ⊤ else ⊥ fi ⇐ ok" ==
  some "a call of 'if x′ = 0 then ⊤ else ⊥ fi' does not satisfy it: x′ = 5"
-- A constant is a specification too, refined or called.
#guard ["⊤ ⇐ ok", "true <== ok", "(⊤) ⇐ ok", "x:= 1. ⊤", "if a then ⊤ else ok fi", "P ⇐ y:= x\n⊤ ⇐ ok"].all
  fun src => specsOf src == .ok ["⊤"]
#guard specsOf "⊥ ⇐ ok || ⊥" == .ok ["⊥"]
#guard ["⊤ ⇐ x:= 1", "true <== x:= 1", "even x ⇐ x:= 1", "x:= 3. ⊤\n⊤ ⇐ x:= 1"].all fun src =>
  ((parseProgram src).toOption.bind fun p => p.run 20 init).map (· 0) == some (.int 1)
#guard failureIn "⊤ ⇐ x:= 1" == none
#guard failureIn "⊥ ⇐ x:= 1" == some "a call of '⊥' does not satisfy it"
-- After an expression, a new line begins a call only if it has a final value: this is an index.
#guard ["x:= 1\n(⊤)", "b:= A\n(x = 0)"].all fun src => specsOf src == .ok []
#guard ["x:= 1.\n(⊤)", "x:= 1\n⊤ ⇐ ok"].all fun src => specsOf src == .ok ["⊤"]
-- So is `even y`, unless the program uses the word as a name.
#guard ["even y ⇐ ok", "(even y) ⇐ ok", "y:= 2. even y", "even (y) ⇐ ok. x:= 1"].map specsOf ==
  [.ok ["even y"], .ok ["even y"], .ok ["even y"], .ok []]
#guard specsOf "odd (y+1) ⇐ ok" == .ok ["odd ( y + 1 )"]
#guard ["even 1:= 2", "even ⇐ ok\ny ⇐ even", "P ⇐ even\ny ⇐ ok\neven ⇐ ok"].all fun src => specsOf src == .ok []
#guard specsOf "b′ ⇐ b:= ⊤" == .ok ["b′"]

-- The text that is one token is read as the same expression when a run tests it.
#guard ["-1 < x′ ∧ ¬b ⇐ ok", "x′ ≥ 1.5 ∨ x′ ≠ [1;2] 0 ⇐ ok", "x′ = 1 ⟸ ⊤ ⇐ ok"].all fun src =>
  match specsOf src with
  | .ok [w] => specsOf (w ++ " ⇐ ok") == .ok [w]
  | _ => false

-- Programs without one read as they did.
#guard ["b:= A\n(i = 1)", "P(a = 1) ⇐ ok", "Q. P(x = 1, y)\nP(a, b) ⇐ ok", "A (i) := x = 1",
    "ensure\nx = 1", "while (x = 1) ∧ y do ok od", "x, y:= y, x = 1", "c! x = 1", "(x:= 1 or ok). ok",
    "b:= if x = 1 then y = 2 else ⊤ fi", "do exit when x = 1. ok od"].all fun src =>
  specsOf src == .ok [] && (readToks src).toOption == (tokenize (src.length + 1) src.toList).toOption

-- A final value is an error anywhere else, and a specification is one binary expression.
#guard ["z:= z′", "z′:= 1", "z:= 1 + (z′)", "ensure z′ = 1", "z′ + 1 ⇐ ok", "z′ = ⇐ ok", "ok′ = 1 ⇐ ok",
  "z′′ = 1 ⇐ ok"].all fun src => (readToks src).toOption.isNone
#guard (parseExpression [] "z′").toOption.isNone

-- Two refinements of one specification are an error, as of one name.
#guard ((parseProgram "z′=1 ⇐ z:= 1\nz' = 1 <== ok").map (·.procs)) == .error "'z′ = 1' is defined twice"

end Demo

end Aptop.ProgramTheory.Interpreter.Lang
