import Ampheck.Twins

/-!
# Tests: what the elaboration of a generated step leaves behind

`ampheck_proofs` elaborates every step of a file within one command, so whatever a
step leaves in the command's state stays until the file is done. A step must leave
its lemma and no info tree, and must leave the recording of info trees as it was,
whether Lean accepts the step or not.
-/

namespace Ampheck.Replay.Elaboration

open _root_.Lean Elab Command

/-- State the step `rel`, proved by `pf`, with info trees recorded or not. Fail
unless it is accepted as `accepted` says, and leaves what a step should leave. -/
def check (record : Bool) (name : Name) (rel pf : Term) (accepted : Bool) : CommandElabM Unit :=
  withEnableInfoTree record do
    let trees := (← getInfoState).trees.size
    let msgs := (← get).messages.toList.length
    let err ← ToLean.defineStep (mkIdent name) #[] rel pf
    let full := (← getCurrNamespace) ++ name
    unless err.isNone == accepted do throwError "{name}: accepted is {err.isNone}"
    unless (← getEnv).contains full == accepted do throwError "{name}: wrong environment"
    unless (← getInfoState).trees.size == trees do throwError "{name}: info trees are kept"
    unless (← getInfoState).enabled == record do throwError "{name}: info recording changed"
    unless (← get).messages.toList.length == msgs do throwError "{name}: messages are kept"

run_cmd do check true `good.step1 (← `(1 + 1 = 2)) (← `(by simp)) true
run_cmd do check true `bad.step1 (← `(1 + 1 = 3)) (← `(by rfl)) false
run_cmd do check false `good.step2 (← `(1 + 1 = 2)) (← `(rfl)) true
run_cmd do check false `bad.step2 (← `(1 + 1 = 3)) (← `(rfl)) false

-- The lemma of a step is an ordinary theorem for what follows.
example : 1 + 1 = 2 := good.step1

end Ampheck.Replay.Elaboration
