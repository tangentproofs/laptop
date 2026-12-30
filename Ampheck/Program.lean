import Ampheck.Expr

/-!
# Programming notation: the rules the kernel computes

aPToP's programming notation is boolean expressions about a prestate `x, y, …`
and a poststate `x′, y′, …`. Five of its definitions cannot be written as a law
of a law file, because a law of a law file rewrites by matching and these
rewrite by *substitution*, or mention every state variable:

* **ok** — `ok = x′=x ∧ y′=y ∧ …`, read either way;
* **assignment** — `x:= e = x′=e ∧ y′=y ∧ …`;
* **sequential composition** — `P. Q = ∃x″, y″, …· P′ ∧ Q″` where `P′` is `P`
  with `x″, y″, …` for `x′, y′, …` and `Q″` is `Q` with `x″, y″, …` for
  `x, y, …`;
* **substitution law** — `x:= e. P = P` with `e` for `x`; over `nat`, when
  `e` may not be a natural number, `x:= e. P = e: nat ∧ P` with `e` for `x`,
  since the assignment then has no final state;
* **concurrent composition** — `P || Q = P ∧ Q`, each process on the variables it
  owns.

and one law of the quantifier theory needs substitution too:

* **one point** — `∃v: d· v = e ∧ b = e: d ∧ b` with `e` for `v`, when `v` does
  not appear in `e`;

and two that do not substitute:

* **domain** — `x: d = ⊤` for a state variable `x` (or `x′`) declared of domain `d`;

* **vacuous quantifier**, which needs to know the domain is not empty —
  `∃v: d· b = b` and `∀v: d· b = b` when `v` does not
  appear in `b`, for the domains `int`, `rat`, `nat` and `bin`.

So these are *rules*: functions from the expression at a place of a line to the
expressions that may replace it, all of them equalities. A rule is offered by the
suggestion pane alongside the laws (`Doc.suggestions`) and cited by name in a
calculation file. Each needs the state the specifications are about, which a
calculation file declares (`state x, y: int`).

A specification may be given a name (`spec R = …`): the rule **definition of R**
replaces `R` by its body and its body by `R`.

## When substitution is allowed

Every rule here is stated in the book for specifications written without
programming notation, and that is the only place the kernel applies it. `x:= e`,
`P. Q` and `ok` mention state variables they do not write (`x:= e` says `y′=y`),
and so does a named specification, so substituting into an expression that holds
one of them would be wrong: the substitution law's `P` and sequential
composition's `P` and `Q` must be free of all of them (`Prog.isPlain`). A
calculation expands them first — by **assignment**, **ok**, or the definition of
a specification — which is how the book proceeds as well.

## Which process owns a variable

Section 8.0 of the book gives each state variable of `P || Q` to one of the two
processes, and then `P || Q` is `P ∧ Q`. A process sees a variable of the other one
as a constant: its initial value. The book leaves the choice to the reader where it
is clear. Here it is decided by what is written (`Prog.assigned`):

* A process owns `x` when it has an assignment `x:= e`, or says something about `x′`.
* Nobody may own a variable twice: then `P || Q` has no meaning, and is refused.
* A variable that neither process owns stays as it is, `x′ = x`, when both are
  programs: that is what they say whichever of them it is given to. When one of them
  is another kind of specification the answer depends on the choice, so it is
  refused, and the writer must say what happens to the variable.

Inside a process `ok`, `x:= e` and `A. B` are about its own variables only. So the
rule expands them all in one step, and no step is made inside a process
(`Expr.operands`). A named specification stands for its body there.

The book does not divide the time variable between the processes. That is not here:
a state variable `t` that both processes assign is refused like any other.
-/

namespace Ampheck

/-- The state a specification is about, and the specifications given names. -/
structure Prog where
  /-- The state variables, each with its domain (`int`, `nat`, `bin`, …). -/
  state : List (String × Expr) := []
  /-- The named specifications and their bodies. -/
  specs : List (String × Expr) := []
  deriving Repr, DecidableEq, Inhabited

/-- A rule the kernel computes. -/
inductive Rule
  /-- `ok`. -/ | ok
  /-- `x:= e`. -/ | assignment
  /-- `P. Q`. -/ | seq
  /-- `P || Q`. -/ | par
  /-- `x:= e. P`. -/ | substitution
  /-- `∃v: d· v = e ∧ b`. -/ | onePoint
  /-- `∃v: d· b` with `v` not in `b`. -/ | vacuous
  /-- A named specification. -/ | definition (name : String)
  /-- `x: d` for a state variable of domain `d`. -/ | domain
  /-- `arithmetic`: a decision, not a rewrite (`Ampheck.Arith`). -/ | arith
  /-- `binary algebra`: a truth table (`Ampheck.Arith`). -/ | binAlg
  deriving Repr, DecidableEq, Inhabited

/-- The name of a variable's final value. -/
def prime (n : String) : String := n ++ "′"

namespace Expr

/-- Whether a name occurs free. -/
def occurs (n : String) (e : Expr) : Bool := e.vars.contains n

/-- A name like `n` not in `avoid`: `n″`, `n‴`, then numbered. -/
def fresh (avoid : List String) (n : String) : String :=
  let cands := [n ++ "″", n ++ "‴"] ++ (List.range 50).map fun k => n ++ "″" ++ toString k
  (cands.find? fun c => !avoid.contains c).getD (n ++ "″?")

/-- Every name that occurs in `e`, free or bound. -/
def allNames : Expr → List String
  | var n => [n]
  | neg a => allNames a
  | app _ a => allNames a
  | bin _ l r => allNames l ++ allNames r
  | cond c x y => allNames c ++ allNames x ++ allNames y
  | quant _ ids d b => ids ++ allNames d ++ allNames b
  | _ => []

/-- Substitute expressions for free identifiers, renaming a quantifier's binder
when it would capture an identifier of what is substituted. The fuel is the
expression's size, which renaming a binder leaves alone. -/
def substFuel : Nat → List (String × Expr) → Expr → Expr
  | 0, _, e => e
  | _ + 1, σ, var n => (σ.lookup n).getD (var n)
  | f + 1, σ, neg a => neg (substFuel f σ a)
  | f + 1, σ, app g a => app g (substFuel f σ a)
  | f + 1, σ, bin o l r => bin o (substFuel f σ l) (substFuel f σ r)
  | f + 1, σ, cond c x y => cond (substFuel f σ c) (substFuel f σ x) (substFuel f σ y)
  | f + 1, σ, quant k ids d b =>
      let σ' := σ.filter fun p => !ids.contains p.1
      let inside := σ'.flatMap fun p => p.2.vars
      let avoid := inside ++ b.allNames ++ ids
      -- A binder that would capture is renamed first.
      let ren := ids.filterMap fun i =>
        if inside.contains i then some (i, fresh avoid i) else none
      let ids' := ids.map fun i => (ren.lookup i).getD i
      let b' := if ren.isEmpty then b else renameVars ren b
      quant k ids' (substFuel f σ d) (substFuel f σ' b')
  | _, _, e => e

/-- Substitute expressions for free identifiers (`substFuel`). -/
def subst (σ : List (String × Expr)) (e : Expr) : Expr := substFuel e.size σ e

/-- The conjunction of a list, `⊤` when it is empty. -/
def conj : List Expr → Expr
  | [] => top
  | e :: es => es.foldl (fun acc x => bin .and acc x) e

/-- The conjuncts of an expression. -/
def conjuncts (e : Expr) : List Expr := flattenOp .and e

end Expr

namespace Prog

/-- Whether an expression is free of programming notation: no `:=`, no `.`,
no `ok`, no named specification. -/
def isPlain (p : Prog) : Expr → Bool
  | .var n => n != "ok" && !(p.specs.any (·.1 == n))
  | .neg a => p.isPlain a
  | .app _ a => p.isPlain a
  | .bin o l r => o != .assign && o != .seq && o != .par && p.isPlain l && p.isPlain r
  | .cond c x y => p.isPlain c && p.isPlain x && p.isPlain y
  | .quant _ _ d b => p.isPlain d && p.isPlain b
  | _ => true

/-- Names a declaration may not take: they already mean something. -/
def reserved : List String :=
  ["ok", "rat", "int", "nat", "bin", "bool", "div", "even", "odd", "log"]

/-- The domains the kernel and its Lean translation know. -/
def domains : List Expr := [.var "rat", .var "int", .var "nat", .var "bin", .var "bool"]

/-- The domain of a state variable, initial or final, at a place where `bound` are rebound, innermost first. -/
def domainAt (p : Prog) (bound : List (String × Expr)) (x : String) : Option Expr :=
  (bound.lookup x).or (p.state.findSome? fun (y, d) => if y == x || prime y == x then some d else none)

/-- Whether the value of an expression is a rational number: it is built by `/`, or
from a variable whose declared domain is `rat`. An identifier that has no declared
domain is an integer, here and in the Lean translation (`ToLean.note`). A comparison
of rationals is a boolean, so it is not rational itself (`rationalArith`); a power
has the domain of its base; and `div`, `log` give integers. -/
def rationalAt (p : Prog) (bound : List (String × Expr)) : Expr → Bool
  | .var x => p.domainAt bound x == some (.var "rat")
  | .bin .rdiv _ _ => true
  | .bin .pow a _ => p.rationalAt bound a
  | .bin .add a b | .bin .sub a b | .bin .mul a b | .cond _ a b =>
      p.rationalAt bound a || p.rationalAt bound b
  | _ => false

/-- Whether arithmetic on `e` is arithmetic of rationals: `e` is a rational number,
or a comparison with one. The kernel and the Lean translation both ask this, so that
they use the same decision for a step. -/
def rationalArith (p : Prog) (bound : List (String × Expr)) (e : Expr) : Bool :=
  p.rationalAt bound e || match e with
    | .bin .lt a b | .bin .gt a b | .bin .le a b | .bin .ge a b | .bin .eq a b
    | .bin .ne a b => p.rationalAt bound a || p.rationalAt bound b
    | _ => false

/-- Whole-number operations and exponents cannot consume rational expressions.
Coercion from integers to rationals is allowed; the reverse requires an explicit
integrality theory, which is not part of this language. -/
def numericWellFormed (p : Prog) (bound : List (String × Expr)) : Expr → Bool
  | .bin .pow a b =>
      !p.rationalAt bound b && p.numericWellFormed bound a && p.numericWellFormed bound b
  | .bin .div a b =>
      !p.rationalAt bound a && !p.rationalAt bound b &&
      p.numericWellFormed bound a && p.numericWellFormed bound b
  | .app _ a => !p.rationalAt bound a && p.numericWellFormed bound a
  | .bin .assign (.var x) a =>
      (p.domainAt bound x == some (.var "rat") || !p.rationalAt bound a) &&
      p.numericWellFormed bound a
  | .bin .mem a (.var d) =>
      (d == "rat" || !p.rationalAt bound a) && p.numericWellFormed bound a
  | .bin _ a b => p.numericWellFormed bound a && p.numericWellFormed bound b
  | .neg a => p.numericWellFormed bound a
  | .cond c a b => p.numericWellFormed bound c && p.numericWellFormed bound a && p.numericWellFormed bound b
  | .quant _ ids d b => p.numericWellFormed (ids.map (·, d) ++ bound) b
  | _ => true

/-- What is said of an expression that is not `numericWellFormed`. -/
def illFormed : String :=
  "a rational expression cannot be used as an integer, exponent or parity argument"

/-- The state variables and then their primes: the parameters of a named
specification. -/
def params (p : Prog) : List String :=
  p.state.map (·.1) ++ p.state.map (prime ·.1)

/-- Whether what `e` says is still said where `names` stand for something else: under
a binder of theirs, or in a part of a sequential composition, which renames the
state. Programming notation is about the whole state. -/
def saysPast (p : Prog) (names : List String) (e : Expr) : Bool :=
  !e.vars.any names.contains && (p.isPlain e || !p.params.any names.contains)

/-- Whether an expression is certainly an element of a domain: rational
expressions may stay in `rat`, while an
`int` assignment cannot consume a rational expression. A `nat` expression
built from numerals and `nat` variables by `+`, `×` and `div` is a `nat`,
and so is every `log`. `bound` are the names rebound at the place of `e`. -/
def staysIn (p : Prog) (d : Expr) (e : Expr) (bound : List (String × Expr) := []) : Bool :=
  if d == .var "int" then !p.rationalAt bound e
  else d != .var "nat" || natExpr e
where
  natExpr : Expr → Bool
    | .num _ => true
    | .var v => p.domainAt bound v == some (.var "nat")
    | .bin .add a b | .bin .mul a b | .bin .div a b => natExpr a && natExpr b
    | .app .log _ => true
    | _ => false

/-- `x′ = e` for `x`, `y′ = y` for every other state variable. -/
def assignBody (p : Prog) (x : String) (e : Expr) : Expr :=
  Expr.conj (p.state.map fun (y, _) =>
    if y == x then .bin .eq (.var (prime y)) e else .bin .eq (.var (prime y)) (.var y))

/-- `x′ = x ∧ y′ = y ∧ …`. -/
def okBody (p : Prog) : Expr :=
  Expr.conj (p.state.map fun (y, _) => .bin .eq (.var (prime y)) (.var y))

/-- `∃x″: X· ∃y″: Y· … P′ ∧ Q″`. -/
def seqBody (p : Prog) (a b : Expr) : Expr :=
  let avoid := a.allNames ++ b.allNames ++ p.state.map (·.1)
  let mids := p.state.map fun (y, d) => (y, d, Expr.fresh avoid y)
  let a' := a.subst (mids.map fun (y, _, m) => (prime y, .var m))
  let b' := b.subst (mids.map fun (y, _, m) => (y, .var m))
  mids.foldr (fun (_, d, m) acc => .quant .ex [m] d acc) (.bin .and a' b')

/-- An expression with the named specifications in it replaced by their bodies, as
the rule **definition** replaces one. -/
def unfoldOnce (p : Prog) : Expr → Expr
  | .var n => (p.specs.lookup n).getD (.var n)
  | .neg a => .neg (unfoldOnce p a)
  | .app f a => .app f (unfoldOnce p a)
  | .bin o l r => .bin o (unfoldOnce p l) (unfoldOnce p r)
  | .cond c x y => .cond (unfoldOnce p c) (unfoldOnce p x) (unfoldOnce p y)
  | .quant k ids d b => .quant k ids (unfoldOnce p d) (unfoldOnce p b)
  | e => e

/-- An expression with no named specification left in it. A body names only
specifications that were named before it, so one pass for each is enough. -/
def unfoldSpecs (p : Prog) (e : Expr) : Expr := p.specs.foldl (fun e _ => p.unfoldOnce e) e

/-- Whether an assignment to `x` is written anywhere in `e`. -/
def assignsTo (x : String) : Expr → Bool
  | .bin .assign (.var y) _ => x == y
  | .bin _ l r => assignsTo x l || assignsTo x r
  | .neg a | .app _ a => assignsTo x a
  | .cond c a b => assignsTo x c || assignsTo x a || assignsTo x b
  | .quant _ _ d b => assignsTo x d || assignsTo x b
  | _ => false

/-- The variables of the state `st` that a process may change: the ones it assigns,
and the ones whose final value it speaks of. The named specifications are unfolded
already. -/
def assigned (st : List (String × Expr)) (e : Expr) : List (String × Expr) :=
  st.filter fun (x, _) => assignsTo x e || e.occurs (prime x)

/-- Whether an expression is a program with its named specifications unfolded: `ok`,
assignments, `.`, `||` and `if … fi` with a plain condition. A program leaves every
variable it does not assign as it is. -/
def isProcess (p : Prog) : Expr → Bool
  | .var n => n == "ok"
  | .bin .assign (.var _) e => p.isPlain e
  | .bin .seq a b | .bin .par a b => isProcess p a && isProcess p b
  | .cond c a b => p.isPlain c && isProcess p a && isProcess p b
  | _ => false

/-- An expression without programming notation, said by a process that owns the
variables `st`: `ok`, assignment and both compositions are about those only. The
error says why some `||` in it has no meaning. The named specifications are unfolded
already. -/
def onState (p : Prog) (st : List (String × Expr)) : Expr → Except String Expr
  | .var n => .ok (if n == "ok" && !p.state.isEmpty then okBody { state := st } else .var n)
  | .neg a => return .neg (← onState p st a)
  | .app f a => return .app f (← onState p st a)
  | .bin .assign (.var x) e =>
      if !st.any (·.1 == x) then .error s!"‘{x}’ is not a state variable"
      else if !p.isPlain e then .error s!"{e.render} cannot be assigned"
      else .ok (assignBody { state := st } x e)
  | .bin .seq a b => return seqBody { state := st } (← onState p st a) (← onState p st b)
  | .bin .par a b => do
      let mine := assigned st a
      let yours := assigned st b
      if let some (x, _) := mine.find? yours.contains then
        throw s!"both processes of ‘||’ assign {x}"
      let rest := st.filter fun v => !mine.contains v && !yours.contains v
      if let some (x, _) := rest.head? then
        for q in [a, b] do
          if !p.isProcess q then
            throw s!"neither process of ‘||’ says what happens to {x}, and {q.render} \
              is not a program, which would leave it as it is"
      let a' ← onState p mine a
      let b' ← onState p yours b
      -- A process that owns nothing and does nothing says nothing.
      let said := [a', b'].filter (· != .top)
      return Expr.conj (said ++ if rest.isEmpty then [] else [okBody { state := rest }])
  | .bin o l r => return .bin o (← onState p st l) (← onState p st r)
  | .cond c x y => return .cond (← onState p st c) (← onState p st x) (← onState p st y)
  | .quant k ids d b => return .quant k ids (← onState p st d) (← onState p st b)
  | e => .ok e

/-- What `a || b` is defined to be (Section 8.0): `a ∧ b`, each on the variables it
owns, or why it has no meaning. -/
def parBody (p : Prog) (a b : Expr) : Except String Expr :=
  p.onState p.state (p.unfoldSpecs (.bin .par a b))

/-- An expression with every `||` replaced by what it is defined to be, or why one of
them has no meaning. The rest of it stays as it is written. -/
def expandPar (p : Prog) : Expr → Except String Expr
  | .bin .par a b => p.parBody a b
  | .bin o l r => return .bin o (← expandPar p l) (← expandPar p r)
  | .neg a => return .neg (← expandPar p a)
  | .app f a => return .app f (← expandPar p a)
  | .cond c x y => return .cond (← expandPar p c) (← expandPar p x) (← expandPar p y)
  | .quant k ids d b => return .quant k ids (← expandPar p d) (← expandPar p b)
  | e => .ok e

/-- Refuse a line that holds a `||` with no meaning. -/
def checkPar (p : Prog) (e : Expr) : Except String Unit := do
  let _ ← p.expandPar e

/-- Declare state variables. This and `declareSpec` are the only ways a
declaration is added, for a proof session and a calculation file alike.

Adding a variable changes what `ok`, `x:= e`, `P. Q` and a named specification
*say*: with `y` in the state, `ok` says `y′ = y` too. So it is refused once a
statement in force (`known`: the laws, and the theorems proved so far) is written
in programming notation, because that statement was made about the smaller
state. -/
def declareState (p : Prog) (known : List Expr) (vs : List (String × Expr)) :
    Except String Prog := do
  if known.any (!p.isPlain ·) then
    throw "a law or theorem in force is already about the state; declare every \
      state variable before it"
  let mut p := p
  for (v, d) in vs do
    -- A domain the translation does not know would be read as `int`, and the Lean
    -- theorem would not say what the calculation says.
    if !domains.contains d then
      throw s!"‘{d.render}’ is not a domain Ampheck knows; it knows int, rat, nat, bin and bool"
    if v.isEmpty || reserved.contains v || v.any (fun c => c == '′' || c == '″' || c == '‴') then
      throw s!"‘{v}’ cannot be a state variable"
    if p.state.any (·.1 == v) then throw s!"‘{v}’ is already a state variable"
    -- A theorem in force that uses the name without a declaration is about an integer,
    -- and need not hold of a rational.
    if d == .var "rat" && known.any (fun e => e.occurs v || e.occurs (prime v)) then
      throw s!"a theorem in force uses ‘{v}’ as an integer; declare it before that theorem"
    if p.specs.any (·.1 == v) then throw s!"‘{v}’ is already a specification"
    p := { p with state := p.state ++ [(v, d)] }
  -- A specification may use a name before its declaration, as an integer.
  if p.specs.any fun (_, e) => !p.numericWellFormed [] e then throw illFormed
  -- A larger state may leave a `||` of a specification with a variable of no process.
  for (n, body) in p.specs do
    (p.checkPar body).mapError (s!"the definition of ‘{n}’: " ++ ·)
  return p

/-- Name a specification. The name must be new to everything in force: a
statement that used it as a plain identifier would change its meaning, and a body
that mentions it — its own, or an earlier one — would make the definition
circular, which could equate a specification with its own negation. -/
def declareSpec (p : Prog) (known : List Expr) (name : String) (body : Expr) :
    Except String Prog := do
  if name.isEmpty || reserved.contains name then
    throw s!"‘{name}’ cannot name a specification"
  if p.specs.any (·.1 == name) then throw s!"‘{name}’ is already a specification"
  if p.state.any (fun (v, _) => v == name || prime v == name) then
    throw s!"‘{name}’ is already a state variable"
  if known.any (·.occurs name) then
    throw s!"a law or theorem in force already uses ‘{name}’; name the \
      specification before it"
  if body.occurs name || p.specs.any (·.2.occurs name) then
    throw s!"the definition of ‘{name}’ would be circular"
  if !p.numericWellFormed [] body then throw illFormed
  (p.checkPar body).mapError (s!"the definition of ‘{name}’: " ++ ·)
  return { p with specs := p.specs ++ [(name, body)] }

/-- The run of existential quantifiers at the front of an expression, outermost
first, and what they quantify. -/
def exPrefix : Expr → List (List String × Expr) × Expr
  | .quant .ex ids d b => let (ps, body) := exPrefix b; ((ids, d) :: ps, body)
  | e => ([], e)

/-- The one-point rule on `∃v: d· b`: when a conjunct of `b` is `v = e` or
`e = v` with `v` not in `e`, the quantifier over `v` goes, `e` replaces `v`, and
`e: d` is kept unless the domain is `int` or `rat` (where every well-typed number
expression is an element).

A run of existentials `∃v: d· ∃w: d′· b` is read as one quantifier — the
order of existentials does not matter — so `v` may be pinned by a conjunct of
the innermost body, as sequential composition writes them. Then `e` must
mention none of the identifiers the run binds, which keeps every quantifier's
scope what it was. -/
def onePointAll (e : Expr) : List (Nat × String × Nat × Expr × Expr) :=
  let (pre, body) := exPrefix e
  let bound := pre.flatMap (·.1)
  let cs := Expr.conjuncts body
  (List.range pre.length).flatMap fun layer =>
    let (ids, d) := pre[layer]!
    ids.flatMap fun v =>
      (List.range cs.length).filterMap fun i => do
        let c ← cs[i]?
        let t ← match c with
          | .bin .eq l r =>
              if l == .var v then some r else if r == .var v then some l else none
          | _ => none
        if bound.any (t.occurs ·) then none
        let rest := (cs.eraseIdx i).map (Expr.subst [(v, t)])
        let mem := if d == .var "int" || d == .var "rat" then [] else [Expr.bin .mem t d]
        let inner := Expr.conj (mem ++ rest)
        let pre' := (pre.set layer (ids.erase v, d)).filter (!·.1.isEmpty)
        some (layer, v, i, t, pre'.foldr (fun (ids', d') acc => .quant .ex ids' d' acc) inner)

/-- The one-point rule's results (`onePointAll`, which also says which layer,
identifier, conjunct and value each one used). -/
def onePoint (e : Expr) : List Expr := (onePointAll e).map (·.2.2.2.2)

/-- The name a rule is cited by. -/
def ruleName : Rule → String
  | .ok => "ok"
  | .assignment => "assignment"
  | .seq => "sequential composition"
  | .par => "concurrent composition"
  | .substitution => "substitution law"
  | .onePoint => "one point"
  | .vacuous => "vacuous quantifier"
  | .definition n => "definition of " ++ n
  | .domain => "domain"
  | .arith => "arithmetic"
  | .binAlg => "binary algebra"

/-- The rules in force: the ones about programs when there is a state, and a definition per
named specification. -/
def rules (p : Prog) : List Rule :=
  -- A proof that declares no state is not about programs, and is offered what
  -- it always was.
  (if p.state.isEmpty then [] else [.ok, .assignment, .seq, .par, .substitution, .onePoint, .vacuous, .domain])
    ++ p.specs.map (.definition ·.1)

/-- What a rule may replace the expression `e` with, at a place where `bound` are
rebound; every result is equal to `e`. -/
def apply (p : Prog) (bound : List (String × Expr)) : Rule → Expr → List Expr
  | .ok, .var "ok" => if p.state.isEmpty then [] else [p.okBody]
  | .ok, e => if !p.state.isEmpty && e == p.okBody then [.var "ok"] else []
  | .assignment, .bin .assign (.var x) v =>
      if p.state.any (·.1 == x) && p.numericWellFormed bound (.bin .assign (.var x) v) then [p.assignBody x v] else []
  | .seq, .bin .seq a b =>
      if p.isPlain a && p.isPlain b && !p.state.isEmpty then [p.seqBody a b] else []
  | .par, .bin .par a b =>
      if p.state.isEmpty then [] else (p.parBody a b).toOption.toList
  | .substitution, .bin .seq (.bin .assign (.var x) v) b =>
      match p.state.lookup x with
      | some d =>
          if !p.isPlain b || !p.numericWellFormed bound (.bin .assign (.var x) v) then [] else
          -- Over a domain that the expression may leave, the assignment has no
          -- final state at all when it does, so its membership stays as a
          -- conjunct: over `nat`, `m:= m–1. P` is `m–1: nat ∧ P` with `m–1` for
          -- `m`, which is `⊥` when `m` is `0`, as the left side is.
          if p.staysIn d v bound then [b.subst [(x, v)]]
          else [.bin .and (.bin .mem v d) (b.subst [(x, v)])]
      | none => []
  | .onePoint, e =>
      let (pre, _) := exPrefix e
      (onePointAll e).filterMap fun (layer, _, _, t, result) =>
        let d := (pre[layer]!).2
        if d != .var "rat" && p.rationalAt bound t then none else some result
  -- A state variable, initial or final, is an element of its domain.
  | .domain, .bin .mem (.var x) d =>
      if p.state.any fun (y, d') => (y == x || prime y == x) && (bound.lookup x).getD d' == d then
        [.top] else []
  -- A domain the kernel knows is not empty, so a quantifier over it that binds
  -- nothing the body mentions can go.
  | .vacuous, .quant k ids d b =>
      if [Expr.var "rat", .var "int", .var "nat", .var "bin"].contains d then
        let used := ids.filter (b.occurs ·)
        if used.length == ids.length then []
        else if used.isEmpty then [b] else [.quant k used d b]
      else []
  | .definition n, e =>
      match p.specs.lookup n with
      | some body => if e == .var n then [body] else if e == body then [.var n] else []
      | none => []
  | _, _ => []

end Prog
end Ampheck
