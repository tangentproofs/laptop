import Lean

/-!
Print, as JSON, the goal at every `sorry` of a Lean file, exactly as Lean
prints it. Used by `scripts/fastexp_steps.py`.

    lake env lean --run scripts/ExtractGoals.lean FILE.lean

The file is elaborated by Lean's own frontend. The goals are read from the
tactic states it records, so no goal text is written by hand.
-/

open Lean Elab Meta

/-- One hypothesis group, as the goal view shows it: `x y : T` or `x : T := v`. -/
def hyps (g : MVarId) : MetaM (Array String) := g.withContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    out := out.push s!"{d.userName.simpMacroScopes} : {(← ppExpr (← instantiateMVars d.type)).pretty}"
  return out

def goalJson (g : MVarId) : MetaM Json := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let tag ← g.getTag
  return Json.mkObj [
    ("case", if tag.isAnonymous then Json.null else toJson tag.eraseMacroScopes.toString),
    ("hyps", toJson (← hyps g)),
    ("target", toJson (← ppExpr ty).pretty),
    ("text", toJson (← ppGoal g).pretty)]

partial def visit (src : FileMap) (ctx? : Option ContextInfo) (t : InfoTree) (acc : Array Json) :
    IO (Array Json) := do
  match t with
  | .context c t => visit src (c.mergeIntoOuter? ctx?) t acc
  | .hole _ => return acc
  | .node i ts =>
    let mut acc := acc
    if let (some ctx, .ofTacticInfo ti) := (ctx?, i) then
      if ti.stx.isOfKind ``Lean.Parser.Tactic.tacticSorry then
        if let some pos := ti.stx.getPos? then
          let p := src.toPosition pos
          let ctx := { ctx with mctx := ti.mctxBefore }
          for g in ti.goalsBefore.take 1 do
            let j ← ctx.runMetaM {} (goalJson g)
            acc := acc.push <| j.mergeObj <| Json.mkObj [
              ("decl", toJson ((ctx.parentDecl?.getD .anonymous).toString)),
              ("line", toJson p.line), ("col", toJson p.column)]
    for t in ts do acc ← visit src ctx? t acc
    return acc

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | throw <| IO.userError "usage: ExtractGoals FILE.lean"
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let (header, pstate, msgs) ← Parser.parseHeader ictx
  let (env, msgs) ← processHeader header {} msgs ictx
  let st := { Command.mkState env msgs {} with infoState.enabled := true }
  let s ← IO.processCommands ictx pstate st
  let mut sorries := 0
  let mut errors := #[]
  for m in s.commandState.messages.toList do
    let txt ← m.data.toString
    if m.severity == .error then errors := errors.push txt
    if m.severity == .warning && (txt.splitOn "declaration uses").length > 1 then
      sorries := sorries + 1
  let mut goals := #[]
  for t in s.commandState.infoState.trees do goals ← visit ictx.fileMap none t goals
  IO.println <| (Json.mkObj [("errors", toJson errors), ("sorry_decls", toJson sorries),
    ("goals", toJson goals)]).pretty
  return if errors.isEmpty then 0 else 1
