import Lean.Elab.Deriving.FromToJson
import Ampheck.Doc

/-!
# Saving and loading a proof

"Using a menu item, a proof in a proof pane can be saved as a file … and the
proof pane can be loaded from a proof file, and the context and suggestions
will be recalculated." A `Doc` is ordinary first-order data, so saving it is
`Lean.Json` and nothing else; the context and the suggestions are not stored,
because they are functions of the document and are recomputed on load.

The file carries a format version so that a later change to the document model
can be recognised rather than misread.
-/

namespace Ampheck

deriving instance Lean.ToJson, Lean.FromJson for BinOp
deriving instance Lean.ToJson, Lean.FromJson for Fn
deriving instance Lean.ToJson, Lean.FromJson for Quant
deriving instance Lean.ToJson, Lean.FromJson for Ty
deriving instance Lean.ToJson, Lean.FromJson for Pos
deriving instance Lean.ToJson, Lean.FromJson for Dir
deriving instance Lean.ToJson, Lean.FromJson for Expr
deriving instance Lean.ToJson, Lean.FromJson for Law
deriving instance Lean.ToJson, Lean.FromJson for Part
deriving instance Lean.ToJson, Lean.FromJson for Line
deriving instance Lean.ToJson, Lean.FromJson for Frame
deriving instance Lean.ToJson, Lean.FromJson for Prog
deriving instance Lean.ToJson, Lean.FromJson for Doc

/-- The version of the save format written by this kernel.

Format 2 records, on each open level, the `Part` of the line it was zoomed in to
— a main operand or a contiguous segment of an association — where format 1
recorded a main operand number. A format 1 file is refused rather than read with
its zooms mistaken for zooms into the whole line.

Growing the *expression* language does not change the format: the derived
encoding keys each node by its constructor, so a file written before `Expr.cond`
or `Expr.quant` existed still reads, and one that uses them is simply a file an
older kernel would not know. -/
def saveFormatVersion : Nat := 2

/-- A proof file: the format version and the document. -/
def toSaveJson (d : Doc) : Lean.Json :=
  Lean.Json.mkObj [("ampheck", Lean.toJson saveFormatVersion), ("doc", Lean.toJson d)]

/-- Read a proof file. The version is under `ampheck`, or under `netty` in a file
saved before the tool was renamed; the format is the same. -/
def ofSaveJson (j : Lean.Json) : Except String Doc := do
  let key := if (j.getObjVal? "ampheck").toOption.isSome then "ampheck"
    else if (j.getObjVal? "netty").toOption.isSome then "netty" else "ampheck"
  let v : Nat ← (j.getObjVal? key).bind Lean.fromJson?
  if v != saveFormatVersion then
    throw s!"this is an Ampheck proof file of format {v}; this kernel writes and \
      reads format {saveFormatVersion}"
  (j.getObjVal? "doc").bind Lean.fromJson?

/-- The text of a proof file. -/
def saveText (d : Doc) : String := (toSaveJson d).pretty ++ "\n"

/-- Read the text of a proof file. -/
def loadText (s : String) : Except String Doc := do
  ofSaveJson (← Lean.Json.parse s)

end Ampheck
