import Ampheck.Lean

/-!
# The Lean twins of the laws

Every law of a shipped law list has a *twin*: a Lean theorem stating it, named
by `Law.twin`, so `Ampheck.Twin.boolean.l7` is the eighth law of
`laws/boolean.laws`. `ampheck_twins` generates them from the law list itself — the
statement is the law's translation (`Ampheck.ToLean.term`), quantified over its
law variables — and proves each one. So the law lists are checked by Lean too,
and a step the kernel takes by a law can be proved in Lean by citing its twin
(`Ampheck.ToLean`), which is what makes the translation of a calculation a proof
*by the laws it names* rather than by automation.

A law the translation cannot state (the quantifier laws, whose bodies are
predicates of the bound variable) has no twin, and a step by it is proved by
automation and said to be.
-/

namespace Ampheck.ToLean

open _root_.Lean (Syntax mkIdent quote Name Term Ident TSyntax)
open _root_.Lean.Elab.Command (CommandElabM CommandElab elabCommand)

/-- The types of a law's variables, by the same inference a theorem's get. -/
def lawTys (l : Law) : Tys := theoremTys [] [unMVar l.stmt]

/-- The statement of a law's twin: `∀ vars, law`. -/
def twinStatement (l : Law) (rational : List String := []) : CommandElabM Term := do
  let env := (lawTys l).map fun (v, t) => (v, if rational.contains v && t == .number then .rational else t)
  let body ← term { env := env, prog := {} } .boolean (unMVar l.stmt)
  l.vars.foldrM (fun v acc => do
    let ty ← leanTy ((env.lookup v).getD .boolean)
    `(∀ $(ident v):ident : $ty, $acc)) body

/-- Whether the translation can state a law: no quantifier. -/
def twinnable (l : Law) : Bool := !l.twin.isEmpty && noQuant l.stmt
where
  noQuant : Expr → Bool
    | .quant .. => false
    | .neg a => noQuant a
    | .app _ a => noQuant a
    | .bin _ l r => noQuant l && noQuant r
    | .cond c x y => noQuant c && noQuant x && noQuant y
    | _ => true

/-- `ampheck_twins boolean` states and proves the twin of every law of a shipped
law list. -/
syntax (name := ampheckTwins) "ampheck_twins " ident : command
syntax (name := ampheckRatTwins) "ampheck_rat_twins " ident : command

open _root_.Lean Elab Command in
@[command_elab ampheckTwins, command_elab ampheckRatTwins] def elabAmpheckTwins : CommandElab := fun stx => do
  let list := stx[1].getId.toString
  let some laws := Proof.shipped list | throwError s!"no shipped law list ‘{list}’"
  for l in laws do
    if !twinnable l then continue
    let st ← twinStatement l (if stx.getKind == ``ampheckRatTwins then (if list == "power" then ["x"] else l.vars) else [])
    let nm := mkIdent (Name.mkSimple ((l.twin.splitOn ".").getLast!))
    let doc := mkNode ``Lean.Parser.Command.docComment
      #[mkAtom "/--", mkAtom s!"{l.name}: {l.stmt.render} -/"]
    let cmd ← `(command|
      $(⟨doc⟩):docComment theorem $nm:ident : $st := by
        intros
        first
          | grind
          | omega
          | ampheck_power
          | (simp only [Ampheck.Calc.Imp, Ampheck.Calc.Rimp] at *; grind))
    elabCommand cmd

end Ampheck.ToLean

namespace Ampheck.Twin.boolean
ampheck_twins boolean
end Ampheck.Twin.boolean

namespace Ampheck.Twin.number
ampheck_twins number
end Ampheck.Twin.number

namespace Ampheck.Twin.power
ampheck_twins power
end Ampheck.Twin.power

namespace Ampheck.Twin.rationalNumber
ampheck_rat_twins number
end Ampheck.Twin.rationalNumber

namespace Ampheck.Twin.rationalPower
ampheck_rat_twins power
end Ampheck.Twin.rationalPower

namespace Ampheck.Twin.refinement
ampheck_twins refinement
end Ampheck.Twin.refinement

/-! ### `law`: a law of the lists as a tactic

`law "duality"` closes a goal, or rewrites it, with the twins of the laws of that
name: a law, as Ampheck states it, used as a tactic in an ordinary Lean proof. It
tries each twin in turn — applied outright, as an equation rewritten left to right
or right to left, or as a simplification — and fails when none of them does. -/

namespace Ampheck.ToLean

/-- `law "NAME"` proves or rewrites the goal by a law of the shipped lists. -/
syntax (name := lawTac) "law " str : tactic

open _root_.Lean Elab Tactic in
@[tactic lawTac] def evalLaw : Tactic := fun stx => do
  let name := (stx[1].isStrLit?).getD ""
  let laws := (Laws.boolean ++ Laws.number ++ Laws.power ++ Laws.refinement).filter fun l => l.name == name && twinnable l
  if laws.isEmpty then throwError s!"there is no law ‘{name}’ with a Lean twin"
  let mut alts : Array (TSyntax `tactic) := #[]
  for l in laws do
    let names := [l.twin] ++
      (if l.twin.startsWith "Ampheck.Twin.number." then [l.twin.replace "Ampheck.Twin.number." "Ampheck.Twin.rationalNumber."]
       else if l.twin.startsWith "Ampheck.Twin.power." then [l.twin.replace "Ampheck.Twin.power." "Ampheck.Twin.rationalPower."] else [])
    for name in names do
      let id := mkIdent name.toName
      alts := alts ++ #[
        ← `(tactic| (apply $id <;> assumption)),
        ← `(tactic| (rw [$id:ident]; done)),
        ← `(tactic| (rw [← $id:ident]; done)),
        ← `(tactic| (simp only [$id:ident]; done)),
        ← `(tactic| rw [$id:ident]),
        ← `(tactic| rw [← $id:ident])]
  let seqs ← alts.mapM fun a => `(Lean.Parser.Tactic.tacticSeq| $a:tactic)
  evalTactic (← `(tactic| first $[| $seqs]*))

end Ampheck.ToLean
