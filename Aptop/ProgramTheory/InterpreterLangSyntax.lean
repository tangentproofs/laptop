import Aptop.ProgramTheory.InterpreterLang
import Aptop.ProgramTheory.InterpreterStmt
import Aptop.ProgramTheory.InterpreterSyntax

/-!
# The concrete syntax of the interpreter's language

A tokenizer and a recursive-descent parser from text to a `Lang.Program`: named
specifications with the programs that refine them, and a main program, over the
values and expressions of `Aptop.ProgramTheory.Interpreter.Lang`. As for the
demonstration syntax, nothing new is denoted: a parsed program is `Prog ℕ Value`
with its definitions, and means its `denote`.

## The grammar

```
file      := ('⊕' 'mod' integer '.'?)? (name params? '⇐' (program | open) | spec '⇐' program | program)*
spec      := exp                                    -- names may be primed: z'
params    := '(' name (',' name)* ')'
open      := 'open' (('uses' | 'assigns') '(' item' (',' item')* ')')* ('.' program)?
item'     := name atom*                             -- a variable, or an item of an array
program   := par ('.' par)* '.'?
par       := choice ('||' choice)*
choice    := statement ('or' statement)*
statement := 'ok' | 'tick'
           | name atom* ':=' exp
           | name (',' name)* ':=' exp (',' exp)*   -- simultaneous
           | name ('(' exp (',' exp)* ')')?         -- a call
           | name atom                              -- a call with one argument
           | spec                                   -- a call
           | name '!' exp | name '?'                -- output, input
           | 'if' exp ('/' exp)? 'then' program ('else' program)? 'fi'
           | name ':=' 'rand' atom
           | 'while' exp 'do' program 'od'
           | 'do' body 'od'
           | 'for' name ':=' exp ';..' exp 'do' program 'od'
           | 'new' name ':=' exp 'in' program 'end'
           | 'ensure' exp | 'assert' exp
           | '(' program ')'
body      := item ('.' item)* '.'?
item      := 'exit' integer? ('when' exp)?
           | 'if' exp 'then' body ('else' body)? 'fi'
           | 'do' body 'od'
           | choice
exp       := imp (('==' | '-->' | '<--') imp)*   -- large = ⇒ ⇐, lowest
imp       := disj (('⇒' | '->' | '<-') imp)?
disj      := conj ('∨' conj)*
conj      := neg (('∧' | 'and') neg)*
neg       := 'not' neg | cmp
cmp       := sum (('=' | '≠' | '<' | '≤' | '>' | '≥') sum)?
sum       := prod (('+' | '-' | '⊕') prod)*
prod      := unary (('×' | '*' | 'div' | 'mod') unary)*
unary     := ('-' | '¬' | '#' | 'even' | 'odd') unary | pow
pow       := app ('^' unary)?
app       := ('log' | 'floor') app | atom atom*
atom      := integer | '⊤' | '⊥' | name | '(' exp ')'
           | '[' ']' | '[' exp (';' exp)* ']'
           | 'if' exp 'then' exp 'else' exp 'fi'
           | '√' name
```

A file is a list of refinements `P ⇐ ...`, as the book develops a program
(Section 4.1.1), and a main program; with no main program the first
specification is run. A name on the right of a refinement is a call, and may be
the name being refined: that is recursion.

A specification may stand for itself, with no name: `y>0 ⇒ z′ = z×x^y ⇐ ...`
refines it, and `z′ = z×x^y` as a statement calls it. A primed name, `z'` or `z′`,
is a final value, and has a meaning only there. `readToks` finds the
specifications and makes each one token, its text, so two are the same when their
texts are, however they are spaced and whether they use the book's symbols or the
ASCII ones. A specification that is called must have a refinement.

`do body od` is the exit-loop of Section 5.2.1, and is compiled to exactly the
refinement the book says it abbreviates: `do A. exit when b. C od` becomes a
fresh specification `L ⇐ A. if b then ok else C. L`, and the loop is a call of
`L`. `exit n when b` leaves `n` loops; the inner loop is then named as the book
does it, so `P ⇐ do A. do B. exit 2 when c. D od. E od` is `P ⇐ A. Q` with
`Q ⇐ B. if c then ok else D. Q`. An exit may not leave a `while`, a local
scope or a choice. `for i:= m;..n do P od` (Section 5.2.3) is the refinement
`F ⇐ if i < n then P. i:= i+1. F else ok`, with `i` local, `n` evaluated once
before the loop, and `P` forbidden to assign `i`.

A specification may have parameters, `P(x, y) ⇐ ...`, and is then called as
`P(e, f)`: the book's `⟨x: D· B⟩ e = (new x: D := e· B)` of Section 5.5.2, the
arguments all computed before any parameter is bound and the body forbidden to
assign a parameter. When it has one parameter, `P i` is `P(i)`: the argument is the one
atom after the name, so `P(i+1)` needs its parentheses. The head of the refinement is
always `P(i) ⇐ ...`, since `Q ⇐ P i ⇐ ...` could also be a call of `P` and then a
refinement of `i`. `x, y:= e, f` likewise computes both values before assigning
either.

`P || Q` is concurrent composition (Section 8.0). It binds tighter than `.` and
looser than `or`, so `x:= x+1. x:= x-1 || y:= x` needs parentheses around the
sequence, as the book writes it. Each process owns the variables it may assign,
through the specifications it calls, and two processes may not assign the same
one; each sees the other's variables only at their initial values. The items of
an array count as separate variables here: `A i:= e || A j:= f` is allowed, and
has no poststate when `i = j` (see `sharePar`).

`if a/b then P else Q fi` is the probabilistic `if` of Section 5.7: `P` with
probability `a/b`, `Q` otherwise; a `/` at the top of a condition can only be a
probability, since integer division is `div`. `x:= rand n` gives `x` each value
`0,..n` with probability `1/n`. `interp --dist` computes the distribution of the
final states.

A name written `c! e` or `c?` anywhere is a channel (Section 9.1.1): `c! e`
outputs `e`, `c?` inputs, `c` in an expression is the last message input and
`√c` says whether one is waiting. The channel's script so far is the list
variable named `c`, so an input script is given as its initial value.

`P ⇐ open uses (x, A i) assigns (y)` names an action and gives it no body, as Hehner
leaves `think i` and `eat i` open (Section 8.1.2). What it does to `y` is not said, and it
changes nothing else. A run takes the simplest action the text permits, which changes
nothing at all (`touch_eq`); for the rule of `P || Q` it assigns `y`. A program after it,
`P ⇐ open. tick`, says what else is known, such as its time. `interp --trace` prints when
each open action happens, with the values it uses (`InterpreterTrace`). `open`, `uses` and
`assigns` are not keywords: `open` is read this way only right after a `⇐`, and only in a
program that does not use the word as a name (`opensActions`).

`a⊕b` is addition modulo `n`, `(a + b) mod n`, with the precedence of `+`. The program
says what `n` is before anything else, `⊕ mod 5`, and has one such `n`.

A number is exact: `1.5` and `1/3` are rationals. `log x` is the binary logarithm, a
single-precision number, and `floor x` rounds down to an integer.
Each applies to all the juxtaposed atoms after it, so `log A i` is `log (A i)` and
`floor log x` is `floor (log x)`, and binds tighter than `^`, as application does
in the book. `log` and `floor` are keywords, so neither can name a variable.

Juxtaposition is indexing, as in the book: `A i` is item `i` of `A`, and
`A i j:= e` assigns an item of a two-dimensional array. Each symbol has an ASCII
spelling: `<==` `=>` `\/` `/\` `!=` `<=` `>=` `*` `(+)` `true` `false`, and `⧧` is
accepted for `≠`. The implications are also `->` and `<-`, except that `<-` right
before a digit is `<` then `-`, so `x<-1` is `x < -1` (write `x <- 1` for `x ⇐ 1`). The book's large
`= ⇒ ⇐` — the same operators at the lowest precedence, below every other — are
`==` `-->` `<--` (or `≡` `⟹` `⟸`), so `a ∧ b == b ∧ a` is `(a ∧ b) = (b ∧ a)`;
the glyph `⇐` is kept for refinement. `¬` binds tightest, as in the book, so `¬x = y` is `(¬x) = y`;
the word `not` binds looser than a comparison, so `not x = y` is `¬(x = y)`.
`even x` and `odd x` are the book's, and mean `x mod 2 = 0` and `x mod 2 = 1`; they are
not keywords: if a program uses `even` anywhere as the name of a variable, a channel or a
specification, or the command line gives it a value, the word is that name in the whole
program. A
comment runs from `--` to the end of the line.
-/

namespace Aptop.ProgramTheory.Interpreter.Lang

open Aptop.ProgramTheory.Interpreter.Demo (Tok Toks)

/-! ### Tokens -/

private def isSpaceChar (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

private def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def isWordStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

private def isWordChar (c : Char) : Bool := isWordStart c || isDigitChar c

/-- The single-character ASCII symbols. -/
private def isSymChar (c : Char) : Bool :=
  c == '+' || c == '-' || c == '*' || c == '(' || c == ')' || c == '=' || c == '.' ||
  c == '<' || c == '>' || c == '[' || c == ']' || c == ';' || c == ',' || c == '#' || c == '^' ||
  c == '!' || c == '?' || c == '/'

/-- The book's symbols, each as the token of its ASCII spelling. -/
private def unicodeTok : Char → Option Tok
  | '≤' => some (.sym "<=")
  | '≥' => some (.sym ">=")
  | '≠' => some (.sym "!=")
  | '⧧' => some (.sym "!=")
  | '⇒' => some (.sym "=>")
  | '⇐' => some (.sym "<==")
  | '≡' => some (.sym "==")
  | '⟹' => some (.sym "-->")
  | '⟸' => some (.sym "<--")
  | '∧' => some (.sym "/\\")
  | '∨' => some (.sym "\\/")
  | '¬' => some (.sym "¬")
  | '×' => some (.sym "*")
  | '√' => some (.sym "√")
  | '⊕' => some (.sym "⊕")
  | '⊤' => some (.word "true")
  | '⊥' => some (.word "false")
  | _ => none

private def digitsToNat (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => digitsToNat (acc * 10 + (c.toNat - 48)) cs

/-- Split text into tokens. The fuel bounds the number of steps; one character at
least is consumed per unit, so the length of the input is always enough. -/
def tokenize : ℕ → List Char → Except String Toks
  | 0, [] => .ok []
  | 0, _ => .error "program too long to tokenize"
  | _ + 1, [] => .ok []
  | f + 1, c :: cs =>
    if isSpaceChar c then tokenize f cs
    else if isDigitChar c then
      let ds := (c :: cs).takeWhile isDigitChar
      let rest := (c :: cs).dropWhile isDigitChar
      match rest with
      | '.' :: d :: more =>
        -- a decimal literal, `1.5`: a point between digits (`1. x` ends a statement)
        if isDigitChar d then
          let fs := (d :: more).takeWhile isDigitChar
          let rest := (d :: more).dropWhile isDigitChar
          do let ts ← tokenize f rest
             .ok (.real (digitsToNat 0 (ds ++ fs)) fs.length :: ts)
        else do let ts ← tokenize f rest; .ok (.num (Int.ofNat (digitsToNat 0 ds)) :: ts)
      | _ => do let ts ← tokenize f rest; .ok (.num (Int.ofNat (digitsToNat 0 ds)) :: ts)
    else if isWordStart c then
      let ws := (c :: cs).takeWhile isWordChar
      let rest := (c :: cs).dropWhile isWordChar
      match rest with
      -- a final value, `z'` or `z′`
      | '\'' :: rest | '′' :: rest =>
        do let ts ← tokenize f rest; .ok (.word (String.ofList (ws ++ ['\''])) :: ts)
      | _ => do let ts ← tokenize f rest; .ok (.word (String.ofList ws) :: ts)
    else
      match c, cs with
      | '-', '-' :: '>' :: rest => do let ts ← tokenize f rest; .ok (.sym "-->" :: ts)
      | '-', '-' :: rest => tokenize f (rest.dropWhile (· != '\n'))
      | '<', '-' :: '-' :: rest => do let ts ← tokenize f rest; .ok (.sym "<--" :: ts)
      | '<', '-' :: d :: rest =>
        -- `x<-1` is `x < -1`: a `<-` right before a digit is `<` then `-`
        if isDigitChar d then do let ts ← tokenize f ('-' :: d :: rest); .ok (.sym "<" :: ts)
        else do let ts ← tokenize f (d :: rest); .ok (.sym "<-" :: ts)
      | '<', ['-'] => .ok [.sym "<-"]
      | '-', '>' :: rest => do let ts ← tokenize f rest; .ok (.sym "=>" :: ts)
      | '=', '=' :: rest => do let ts ← tokenize f rest; .ok (.sym "==" :: ts)
      | ':', '=' :: rest => do let ts ← tokenize f rest; .ok (.sym ":=" :: ts)
      | '(', '+' :: ')' :: rest => do let ts ← tokenize f rest; .ok (.sym "⊕" :: ts)
      | '|', '|' :: rest => do let ts ← tokenize f rest; .ok (.sym "||" :: ts)
      | '<', '=' :: '=' :: rest => do let ts ← tokenize f rest; .ok (.sym "<==" :: ts)
      | '<', '=' :: rest => do let ts ← tokenize f rest; .ok (.sym "<=" :: ts)
      | ';', '.' :: '.' :: rest => do let ts ← tokenize f rest; .ok (.sym ";.." :: ts)
      | '>', '=' :: rest => do let ts ← tokenize f rest; .ok (.sym ">=" :: ts)
      | '!', '=' :: rest => do let ts ← tokenize f rest; .ok (.sym "!=" :: ts)
      | '=', '>' :: rest => do let ts ← tokenize f rest; .ok (.sym "=>" :: ts)
      | '/', '\\' :: rest => do let ts ← tokenize f rest; .ok (.sym "/\\" :: ts)
      | '\\', '/' :: rest => do let ts ← tokenize f rest; .ok (.sym "\\/" :: ts)
      | _, _ =>
        match unicodeTok c with
        | some t => do let ts ← tokenize f cs; .ok (t :: ts)
        | none =>
          if isSymChar c then
            do let ts ← tokenize f cs; .ok (.sym (String.singleton c) :: ts)
          else .error s!"unexpected character '{c}'"

/-! ### Names -/

/-- The words that are not names. -/
def keywords : List String :=
  ["ok", "tick", "ensure", "assert", "if", "then", "else", "fi", "while", "do", "od",
   "new", "in", "end", "or", "and", "not", "true", "false", "div", "mod",
   "exit", "when", "for", "var", "proc", "print", "rand",
   "log", "floor"]

/-- Whether a word is a keyword. -/
def isKeyword (w : String) : Bool := keywords.contains w

/-- The index a name stands for in a table, adding it if it is new. -/
def intern (w : String) (names : List String) : ℕ × List String :=
  match names.idxOf? w with
  | some k => (k, names)
  | none => (names.length, names ++ [w])

/-- The parameters of a definition's head after its `(`, up to the `⇐`. -/
def scanParams : Toks → Option (List String × Toks)
  | .word p :: .sym ")" :: .sym "<==" :: ts => some ([p], ts)
  | .word p :: .sym "," :: ts => (scanParams ts).map fun (ps, ts) => (p :: ps, ts)
  | _ => none

/-- The specifications defined by a refinement `name ⇐ ...` or
`name(p, q, ...) ⇐ ...` anywhere in the tokens, with their parameters, in order
of their first definition. -/
def scanDefs : ℕ → Toks → List (String × List String) → List (String × List String)
  | 0, _, acc => acc
  | f + 1, .word w :: .sym "<==" :: ts, acc =>
    scanDefs f ts (if acc.any (·.1 == w) then acc else acc ++ [(w, [])])
  | f + 1, .word w :: rest@(.sym "(" :: ts), acc =>
    match scanParams ts with
    | some (ps, ts) => scanDefs f ts (if acc.any (·.1 == w) then acc else acc ++ [(w, ps)])
    | none => scanDefs f rest acc
  | f + 1, .spec w :: .sym "<==" :: ts, acc =>
    scanDefs f ts (if acc.any (·.1 == w) then acc else acc ++ [(w, [])])
  | f + 1, _ :: ts, acc => scanDefs f ts acc
  | _, [], acc => acc

/-- The declaration `⊕ mod n` that a program may begin with, and the tokens after it.
Only there: later, `⊕ mod` could be an unfinished expression. -/
def parseModulus : Toks → Except String (Option ℕ × Toks)
  | .sym "⊕" :: .word "mod" :: .num (.ofNat (n + 1)) :: ts =>
    .ok (some (n + 1), match ts with
      | .sym "." :: ts => ts
      | ts => ts)
  | .sym "⊕" :: _ => .error "the declaration of ⊕ is ⊕ mod n, with n a positive integer"
  | ts => .ok (none, ts)

/-- The channels: the names written `c! e` or `c?` anywhere in the tokens. -/
def scanChans : Toks → List String → List String
  | .word c :: ts, acc =>
    match ts with
    | .sym "!" :: _ | .sym "?" :: _ => scanChans ts (if acc.contains c then acc else acc ++ [c])
    | _ => scanChans ts acc
  | _ :: ts, acc => scanChans ts acc
  | [], acc => acc
termination_by structural ts => ts

/-- Whether a token can begin an atom, so that juxtaposition continues: not a
keyword, and not the name of a specification. -/
def startsAtom (procs : List String) : Tok → Bool
  | .num _ | .real _ _ => true
  | .word w => w == "true" || w == "false" || (!isKeyword w && !procs.contains w)
  | .sym s => s == "(" || s == "[" || s == "√"
  | .spec _ => false

/-- Whether tokens that follow a name are the indices of an assignment's target:
atoms, up to a `:=`. `depth` counts the brackets and `if`s that are open. -/
def isTarget (procs : List String) : ℕ → Toks → Bool
  | 0, .sym ":=" :: _ => true
  | depth, t :: ts =>
    match t with
    | .sym "(" | .sym "[" | .word "if" => isTarget procs (depth + 1) ts
    | .sym ")" | .sym "]" | .word "fi" => depth != 0 && isTarget procs (depth - 1) ts
    | t => (depth != 0 || startsAtom procs t) && isTarget procs depth ts
  | _, [] => false
termination_by structural _ ts => ts

/-- Whether a token can begin what `even` or `odd` is of: an atom, or `log`, `floor`,
`#` or `if`, none of which can come after a name. (`-` can: `even - 1`.) -/
def startsOperand (procs : List String) (t : Tok) : Bool :=
  startsAtom procs t || [Tok.word "log", .word "floor", .word "if", .sym "#"].contains t

/-- Whether the tokens anywhere use the word `w` as a name and not as an operator:
with no operand after it (`w:= e`, `x, w:= e, f`, `new w := e`, `P(w)`, `w + 1`, `w?`,
`w ⇐ ...`), or as the target of an element assignment (`w i:= e`). -/
def usedAsName (procs : List String) (w : String) : Toks → Bool
  | [] => false
  | t :: ts =>
    (t == .word w && (!(ts.head?.map (startsOperand procs)).getD false || isTarget procs 0 ts)) ||
      usedAsName procs w ts
termination_by structural ts => ts

/-- Which of `even` and `odd` are operators in a program: those that are not names
already in use, nor used as names anywhere in it. The whole program decides, so the
order of its refinements does not matter. -/
def parityOps (names procs : List String) (ts : Toks) : List String :=
  ["even", "odd"].filter fun w =>
    !names.contains w && !procs.contains w && !usedAsName procs w ts

/-- The mark that `readToks` puts after `P ⇐ open` at the end of a line. Without it,
`open i:= e` on one line and `open` with `i:= e` on the next would be the same tokens. -/
def openMark : Tok := .sym "\n"

/-- Whether the tokens use the word `open` other than as `P ⇐ open`, `P ⇐ open. ...` or
`P ⇐ open uses ...`: then it is a name. `afterArrow` says the last token was `⇐`.
`P ⇐ open i:= e` on one line assigns an item of the array `open`, whatever the index
is; on the next line, `i:= e` begins the main program (`openMark`). -/
def usesOpenAsName : Bool → Toks → Bool
  | _, [] => false
  | afterArrow, .word w :: ts =>
    (w == "open" && (!afterArrow || match ts with
      | .word v :: .sym "(" :: _ => v != "uses" && v != "assigns" && isTarget [] 0 ts
      | .sym s :: _ => if s == "(" then isTarget [] 0 ts else s != "." && Tok.sym s != openMark
      | _ => isTarget [] 0 ts)) || usesOpenAsName false ts
  | _, .sym s :: ts => usesOpenAsName (s == "<==") ts
  | _, _ :: ts => usesOpenAsName false ts
termination_by structural _ ts => ts

/-- Whether `P ⇐ open` leaves `P` open in a program: when `open` is not a name already in
use, nor used as a name anywhere in it. The whole program decides, as for `parityOps`. -/
def opensActions (names procs : List String) (ts : Toks) : Bool :=
  !names.contains "open" && !procs.contains "open" && !usesOpenAsName false ts

/-- Whether a word can name a variable given a value on the command line. -/
def validName (w : String) : Bool :=
  !w.isEmpty && !isKeyword w && (w.toList.head?.map fun c => c.isAlpha || c == '_').getD false &&
    w.toList.all fun c => c.isAlphanum || c == '_'

/-! ### Programs, and what the b4 compiler makes of them -/

open Aptop.ProgramTheory.CompileB4 (Stmt randStmt)

/-- What the shadow statements must be: one or more, and when there is one, with
no communication, the program as read. -/
def PB.Sound (p : P) (s : Except String (List Stmt)) : Prop :=
  ∀ ss, s = .ok ss → ss ≠ [] ∧ ∀ st, ss = [st] → st.commFree = true → st.toProg = p

/-- A program as read, with what the b4 compiler makes of it (`CompileB4.Stmt`):
the statements of its processes — one, unless it is a `||` — or why it has none.
The two agree (`sound`): a lone statement without communication means the program
(`Stmt.toProg`). -/
structure PB where
  /-- The program. -/
  p : P
  /-- Its processes' statements, or why the compiler does not take it. -/
  s : Except String (List Stmt)
  /-- They agree. -/
  sound : PB.Sound p s

namespace PB

/-- A program the compiler takes as the statement `s`. -/
def of (p : P) (s : Stmt) (h : s.commFree = true → s.toProg = p) : PB :=
  ⟨p, .ok [s], fun ss e => by
    cases e; exact ⟨by simp, fun st hs hc => by cases hs; exact h hc⟩⟩

/-- A program the compiler does not take. -/
def no (p : P) (what : String) : PB :=
  ⟨p, .error s!"the b4 compiler does not take {what}", fun _ e => by cases e⟩

/-- The one statement of a program that is not a `||`. -/
def one (b : PB) : Except String Stmt := do
  match ← b.s with
  | [s] => .ok s
  | _ => .error "the b4 compiler takes a || only as the whole program, each process in parentheses"

theorem one_ok {b : PB} {st : Stmt} (h : b.one = .ok st) : b.s = .ok [st] := by
  unfold one at h
  cases hs : b.s with
  | error e => rw [hs] at h; cases h
  | ok ss =>
    rw [hs] at h
    match ss, h with
    | [s], h => cases h; rfl

/-- The statement of a lone program means it, if it does not communicate. -/
theorem one_sound {b : PB} {st : Stmt} (h : b.one = .ok st) (hc : st.commFree = true) :
    st.toProg = b.p :=
  (b.sound _ (one_ok h)).2 st rfl hc

/-- A statement built of the lone statements of parts. -/
theorem sound_of {p : P} {mk : Stmt → Stmt → Stmt} {a b : PB}
    (h : ∀ sa sb, a.one = .ok sa → b.one = .ok sb → (mk sa sb).commFree = true →
      (mk sa sb).toProg = p) :
    Sound p (do .ok [mk (← a.one) (← b.one)]) := by
  intro ss e
  cases ha : a.one with
  | error _ => rw [ha] at e; cases e
  | ok sa =>
    cases hb : b.one with
    | error _ => rw [ha, hb] at e; cases e
    | ok sb =>
      rw [ha, hb] at e; cases e
      exact ⟨by simp, fun st hs hc => by cases hs; exact h sa sb ha hb hc⟩

theorem sound_of₁ {p : P} {mk : Stmt → Stmt} {a : PB}
    (h : ∀ sa, a.one = .ok sa → (mk sa).commFree = true → (mk sa).toProg = p) :
    Sound p (do .ok [mk (← a.one)]) := by
  intro ss e
  cases ha : a.one with
  | error _ => rw [ha] at e; cases e
  | ok sa =>
    rw [ha] at e; cases e
    exact ⟨by simp, fun st hs hc => by cases hs; exact h sa ha hc⟩

/-- `ok`. -/
def ok : PB := of .ok .ok fun _ => rfl

/-- A call. -/
def call (k : ℕ) : PB := of (.call k) (.call k) fun _ => rfl

/-- `x:= e`. -/
def assign (x : ℕ) (e : Exp) : PB := of (Lang.assign x e) (.assign x e) fun _ => rfl

/-- `P. Q`. -/
def seq (a b : PB) : PB :=
  ⟨.seq a.p b.p, do .ok [.seq (← a.one) (← b.one)], sound_of fun sa sb ha hb hc => by
    simp only [Stmt.commFree, Bool.and_eq_true] at hc
    simp [Stmt.toProg, one_sound ha hc.1, one_sound hb hc.2]⟩

/-- `if c then P else Q fi`. -/
def ifThen (c : Exp) (a b : PB) : PB :=
  ⟨Lang.ifThen c a.p b.p, do .ok [.cond c (← a.one) (← b.one)], sound_of fun sa sb ha hb hc => by
    simp only [Stmt.commFree, Bool.and_eq_true] at hc
    simp [Stmt.toProg, one_sound ha hc.1, one_sound hb hc.2]⟩

/-- `while c do P od`. -/
def loop (c : Exp) (a : PB) : PB :=
  ⟨Lang.loop c a.p, do .ok [.loop c (← a.one)], sound_of₁ fun sa ha hc => by
    simp only [Stmt.commFree] at hc
    simp [Stmt.toProg, one_sound ha hc]⟩

/-- `new x := e in P end`. -/
def declare (x : ℕ) (e : Exp) (a : PB) : PB :=
  ⟨Lang.declare x e a.p, do .ok [.scope x e (← a.one)], sound_of₁ fun sa ha hc => by
    simp only [Stmt.commFree] at hc
    simp [Stmt.toProg, one_sound ha hc]⟩

/-- `P or Q`. -/
def choice (a b : PB) : PB :=
  ⟨.or a.p b.p, do .ok [.choice (← a.one) (← b.one)], sound_of fun sa sb ha hb hc => by
    simp only [Stmt.commFree, Bool.and_eq_true] at hc
    simp [Stmt.toProg, one_sound ha hc.1, one_sound hb hc.2]⟩

/-- `if a/b then P else Q fi`. -/
def prob (a b : Exp) (p q : PB) : PB :=
  ⟨probIf a b p.p q.p, do .ok [.prob a b (← p.one) (← q.one)], sound_of fun sa sb ha hb hc => by
    simp only [Stmt.commFree, Bool.and_eq_true] at hc
    simp [Stmt.toProg, one_sound ha hc.1, one_sound hb hc.2]⟩

/-- `P || Q`. -/
def par (a b : PB) : PB :=
  ⟨.par (fun _ => false) a.p b.p, do .ok ((← a.s) ++ (← b.s)), fun ss e => by
    cases ha : a.s with
    | error _ => rw [ha] at e; cases e
    | ok sa =>
      cases hb : b.s with
      | error _ => rw [ha, hb] at e; cases e
      | ok sb =>
        rw [ha, hb] at e; cases e
        have h₁ := (a.sound _ ha).1; have h₂ := (b.sound _ hb).1
        refine ⟨by simp [h₁], fun st hs _ => ?_⟩
        -- two processes, each with a statement, are never one statement
        have := congrArg List.length hs
        simp only [List.length_append, List.length_singleton] at this
        have := List.length_pos_of_ne_nil h₁; have := List.length_pos_of_ne_nil h₂
        omega⟩

end PB

/-- A specification with no body, `P(p, q) ⇐ open uses (...) assigns (...)`. An item is a
variable with its indices: none for the variable, `[i]` for `A i`. -/
structure Action where
  /-- The specification. -/
  proc : ℕ
  /-- Its parameters, as variables. -/
  params : List ℕ
  /-- What it uses. -/
  uses : List (ℕ × List Exp) := []
  /-- What it may assign. -/
  assigns : List (ℕ × List Exp) := []

/-- The parser's state. -/
structure PS where
  /-- The tokens not yet read. -/
  toks : Toks
  /-- The variables: variable `k` is written `names[k]`. -/
  names : List String
  /-- The specifications: those defined in the source first, then the loops'. -/
  procs : List String
  /-- The definitions read so far. -/
  bodies : List (ℕ × PB)
  /-- The parameters of each specification, as variables. -/
  params : List (List ℕ)
  /-- The channels: each name with its script variable and its read cursor. -/
  chans : List (String × ℕ × ℕ)
  /-- Whether the program is a network of communicating processes
  (`Network`): then `c! e` and `c?` are marks for the network's output and
  input, and `c` is the variable an input stores its message in. -/
  net : Bool
  /-- In a network, the channels whose `√c` the expressions read since the last
  statement use: each is a `check` the statement must do first. -/
  pending : List ℕ := []
  /-- The arrays that both processes of some `||` assign, each with the hidden
  variable that lists the items assigned so far (`sharePar`). -/
  shared : List (ℕ × ℕ) := []
  /-- The variables with an item assigned somewhere, `A i:= e`. -/
  indexed : List ℕ := []
  /-- Which of `even` and `odd` are operators: those the program does not use as names. -/
  parity : List String := []
  /-- Whether numbers that are not integers are single-precision numbers, as on b4: then
  `1.5` is a real and `/` is `rdiv`. If not, both are exact. -/
  float : Bool := false
  /-- The `n` of `⊕`, addition modulo `n`, if the program declares it. -/
  modulus : Option ℕ := none
  /-- Whether `P ⇐ open` leaves `P` open (`opensActions`). -/
  opens : Bool := false
  /-- The open actions read so far. -/
  actions : List Action := []

/-- `c! e` in a network: a mark on the channel's (otherwise unused) cursor
variable, read by `Network`'s translation as output. As a program it does nothing. -/
def netSend (r : ℕ) (e : Exp) : P := .newLocal r e.eval .ok

/-- `c?` in a network: a mark on the channel's variable, read as input into it. -/
def netRecv (M : ℕ) : P := .newLocal M (fun _ => .int 0) .ok

/-- `x:= √c` in a network: a mark on the channel's hidden variable `#c.ready`,
read by `Network`'s translation as the check, which keeps the answer there. -/
def netCheck (q : ℕ) : P := .newLocal q (fun _ => .bool false) .ok

/-- A program is a network when it has channels and a `||`. -/
def isNet (chans : List (String × ℕ × ℕ)) (ts : Toks) : Bool :=
  !chans.isEmpty && ts.any fun | .sym "||" => true | _ => false

/-- The state in which a lone expression is read: there are no specifications and no
channels. `parity` says which of `even` and `odd` are operators; `float` and `modulus`
are the fields of those names. -/
def PS.forExp (toks : Toks) (names parity : List String) (float : Bool := false)
    (modulus : Option ℕ := none) : PS :=
  { toks, names, procs := [], bodies := [], params := [], chans := [], net := false, parity,
    float, modulus }

/-- The state with other tokens. -/
def PS.at (st : PS) (ts : Toks) : PS := { st with toks := ts }

private def expectSym (s : String) (st : PS) : Except String PS :=
  match st.toks with
  | .sym t :: rest => if t == s then .ok (st.at rest) else .error s!"expected '{s}', found '{t}'"
  | t :: _ => .error s!"expected '{s}', found '{t.render}'"
  | [] => .error s!"expected '{s}', found the end of the program"

private def expectWord (w : String) (st : PS) : Except String PS :=
  match st.toks with
  | .word v :: rest => if v == w then .ok (st.at rest) else .error s!"expected '{w}', found '{v}'"
  | t :: _ => .error s!"expected '{w}', found '{t.render}'"
  | [] => .error s!"expected '{w}', found the end of the program"

/-- A variable's name, interned. -/
def parseName (st : PS) : Except String (ℕ × PS) :=
  match st.toks with
  | .word w :: rest =>
    if isKeyword w then .error s!"expected a name, found the keyword '{w}'"
    else if st.procs.contains w then .error s!"'{w}' names a specification, not a variable"
    else if st.chans.any (·.1 == w) then .error s!"'{w}' is a channel: write to it with {w}! e"
    else let (x, names) := intern w st.names; .ok (x, { st with toks := rest, names := names })
  | t :: _ => .error s!"expected a name, found '{t.render}'"
  | [] => .error "expected a name, found the end of the program"

/-- `p`, after the checks `cs` (channel numbers) that its expressions need. -/
def PS.checksThen (st : PS) (cs : List ℕ) (p : PB) : PB :=
  cs.eraseDups.foldr (fun k acc => match st.chans[k]? with
    | some (c, _, _) =>
      match st.names.idxOf? ("#" ++ c ++ ".ready") with
      | some q => PB.seq (PB.of (netCheck q) (.check k q) fun h => by simp [Stmt.commFree] at h) acc
      | none => acc
    | none => acc) p

/-- `p`, then the checks `cs`: a loop's condition is checked again after its body. -/
def PS.thenChecks (st : PS) (cs : List ℕ) (p : PB) : PB :=
  match cs with
  | [] => p
  | _ => PB.seq p (st.checksThen cs PB.ok)

/-- `p`, after the checks its expressions read; and no checks pending. -/
def PS.withChecks (st : PS) (p : PB) : PB × PS :=
  (st.checksThen st.pending p, { st with pending := [] })

/-- The checks pending, and none any more. -/
def PS.takePending (st : PS) : List ℕ × PS := (st.pending, { st with pending := [] })

/-- A fresh specification for a loop to be compiled to. -/
def newProc (tag : String) (st : PS) : ℕ × PS :=
  (st.procs.length, { st with procs := st.procs ++ [tag ++ "#" ++ toString st.procs.length] })

/-- A fresh variable no source can name, for a loop's bound. -/
def newHidden (st : PS) : ℕ × PS :=
  (st.names.length, { st with names := st.names ++ ["#" ++ toString st.names.length] })

/-- Record a definition. -/
def PS.define (st : PS) (k : ℕ) (body : PB) : PS := { st with bodies := st.bodies ++ [(k, body)] }

/-- Fresh hidden variables, one for each of a list. -/
def newHiddens {α : Type} : List α → PS → List ℕ × PS
  | [], st => ([], st)
  | _ :: as, st =>
    let (t, st) := newHidden st
    let (ts, st) := newHiddens as st
    (t :: ts, st)

/-- `new t₁ := e₁ in ... new tₙ := eₙ in p`: every value computed before any is
used, which is what a simultaneous assignment and a call with arguments need. -/
def declareAll : List (ℕ × Exp) → PB → PB
  | [], p => p
  | (t, e) :: rest, p => PB.declare t e (declareAll rest p)

/-- A call `P(a, b, ...)` of a specification with parameters `p, q, ...`: the
book's `⟨p: D· B⟩ a = (new p: D := a· B)` (Section 5.5.2), the arguments all
evaluated before any parameter is bound. -/
def callWith (k : ℕ) (ps : List ℕ) (args : List Exp) (st : PS) : PB × PS :=
  match ps, args with
  | [p], [a] => (PB.declare p a (PB.call k), st)
  | _, _ =>
    let (ts, st) := newHiddens args st
    (declareAll (ts.zip args) (declareAll (ps.zip (ts.map Exp.var)) (PB.call k)), st)

/-- `x, y, ...:= e, f, ...`: the values all computed before any is assigned. -/
def assignAll (xs : List ℕ) (es : List Exp) (st : PS) : PB × PS :=
  let (ts, st) := newHiddens es st
  let sets : List PB := (xs.zip ts).map fun (x, t) => PB.assign x (.var t)
  (declareAll (ts.zip es) (sets.foldr (fun a b => if b.p matches .ok then a else PB.seq a b) PB.ok),
    st)

/-! ### The items of an array as separate variables

An array is one list variable, so `A 0:= x || A 1:= y` has two processes that
assign `A`. In the book's rule for `P||Q` they are still separate: they assign
different items. The interpreter then runs each process on its own `A`, and
afterward takes from each the items that it assigned. For that, an assignment to
such an array first lists its item in a hidden variable. An item is a path: `[2]`
for `A 2:= e`, `[2; 0]` for `A 2 0:= e`, and `[nil]`, the whole array, for
`A:= e`. -/

/-- Whether the item `p` is `q`, or `q` is inside it. -/
def itemCovers (p q : Value) : Bool := p.toList.isPrefixOf q.toList

/-- Add an item to a list of items, unless it is there or is inside one that is. -/
def addItem (items p : Value) : Value :=
  if items.toList.any (itemCovers · p) then items else .list (items.toList ++ [p])

/-- The item at a path. -/
def itemAt (v p : Value) : Value := p.toList.foldl (fun v i => v.index i.toInt) v

/-- `a`, with the listed items taken from `b`. -/
def takeItems (a b items : Value) : Value :=
  items.toList.foldl (fun a p => a.update (p.toList.map Value.toInt) (itemAt b p)) a

/-- An item that is in both lists, or inside an item of the other list. -/
def commonItem (ps qs : Value) : Option Value :=
  ps.toList.findSome? fun p => qs.toList.findSome? fun q =>
    if itemCovers p q then some q else if itemCovers q p then some p else none

/-- `p`, after listing the item `idx` of each of the variables `xs` that is a
shared array. The indices have the values they have before `p`. -/
def PS.listing (st : PS) (xs : List ℕ) (idx : List Exp) (p : PB) : PB :=
  xs.foldr (fun x p => match st.shared.lookup x with
    | some m => PB.no (.seq (.assign m fun s =>
        addItem (s m) (.list (idx.map fun i => .int (i.eval s).toInt))) p.p)
        "a || of processes that assign one array"
    | none => p) p

/-- `new x:= e in p end`: a local array has a list of assigned items of its own. -/
def PS.declaring (st : PS) (x : ℕ) (e : Exp) (p : PB) : PB :=
  match st.shared.lookup x with
  | some m => PB.declare m .nil (PB.declare x e p)
  | none => PB.declare x e p

/-- `x:= e`, or `x i j:= e` with the indices `idx`. -/
def storeAt (x : ℕ) (idx : List Exp) (e : Exp) : PB :=
  match idx with
  | [] => PB.assign x e
  | [i] =>
    -- as an index, `i` is no list literal (`parseAtom` reads `[` as a list)
    match hi : i.items? with
    | none => PB.of (assignIdx x [i] e) (.store x i e) fun _ => by
        simp [Stmt.toProg, hi]
    | some _ => PB.no (assignIdx x [i] e) "a list as an index"
  -- the b4 compiler lays a two-dimensional array out by rows (`B4Program.prepare`)
  | [i, j] => PB.of (assignIdx x [i, j] e) (.store x (Exp.ofList [i, j]) e)
      fun _ => by simp [Stmt.toProg]
  | _ => PB.no (assignIdx x idx e) "an assignment at more than two indices"

/-- The value of an item: `A i j` for the variable `A` with the indices `[i, j]`. -/
def itemExp (v : ℕ × List Exp) : Exp := v.2.foldl .index (.var v.1)

/-- What a run does for an open action that may assign the items `vs`: `v:= v` for each.
It changes nothing (`touch_eq`), and it makes them the variables of the process that
does the action, as `P || Q` needs. -/
def PS.touch (st : PS) : List (ℕ × List Exp) → PB
  | [] => PB.ok
  | [v] => st.listing [v.1] v.2 (storeAt v.1 v.2 (itemExp v))
  | v :: vs => PB.seq (st.listing [v.1] v.2 (storeAt v.1 v.2 (itemExp v))) (st.touch vs)

/-- `n` things, for a message. -/
def plural (n : ℕ) (thing : String) : String :=
  if n == 1 then s!"1 {thing}" else s!"{n} {thing}s"

/-! ### Expressions -/

/-- The left-associative operators at each level of precedence: `∨` at 1, `∧` at
2, `+ -` at 4, `× div mod` at 5. -/
def leftOp : ℕ → Tok → Option BinOp
  | 1, .sym "\\/" => some .or
  | 2, .sym "/\\" => some .and
  | 2, .word "and" => some .and
  | 4, .sym "+" => some .add
  | 4, .sym "-" => some .sub
  | 5, .sym "*" => some .mul
  | 5, .word "div" => some .div
  | 5, .word "mod" => some .mod
  | 5, .sym "/" => some .qdiv
  | _, _ => none

/-- The operator the parser makes of one it reads: `/` is `rdiv` when numbers are
single-precision ones. -/
def PS.numOp (st : PS) : BinOp → BinOp
  | .qdiv => if st.float then .rdiv else .qdiv
  | op => op

/-- The value of a decimal literal, `m × 10⁻ᵉ`. -/
def PS.decimal (st : PS) (m e : ℕ) : Value :=
  if st.float then .real (Float32.ofScientific m true e).toBits else .ofRat (mkRat m (10 ^ e))

/-- The two sides of a quotient `a/b`. -/
def Exp.quotient? : Exp → Option (Exp × Exp)
  | .bin .rdiv a b | .bin .qdiv a b => some (a, b)
  | _ => none

/-- The comparisons. -/
def cmpOp : Tok → Option BinOp
  | .sym "=" => some .eq
  | .sym "!=" => some .ne
  | .sym "<" => some .lt
  | .sym "<=" => some .le
  | .sym ">" => some .gt
  | .sym ">=" => some .ge
  | _ => none

/-- `even` or `odd` as an operator, with the remainder it asks for: only before an
operand, and only when the program does not use the word as a name (`parityOps`). -/
def parityOp (st : PS) : Option ℤ :=
  match st.toks with
  | .word w :: t :: _ =>
    if st.parity.contains w && startsOperand st.procs t then some (if w == "even" then 0 else 1)
    else none
  | _ => none

private def headTok (st : PS) : Option Tok := st.toks.head?

private def advance (st : PS) : PS := st.at st.toks.tail

mutual

/-- `exp := imp (('==' | '-->' | '<--') imp)*`: the book's large `= ⇒ ⇐`, the
same operators at the lowest precedence, associating to the left. -/
def parseExp (fuel : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 => do
    let (a, st) ← parseImp f st
    parseBigTail f a st
termination_by structural fuel

/-- The rest of a chain of large operators. -/
def parseBigTail (fuel : ℕ) (a : Exp) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    match headTok st with
    | some (.sym "==") => do
      let (b, st) ← parseImp f (advance st)
      parseBigTail f (.bin .eq a b) st
    | some (.sym "-->") => do
      let (b, st) ← parseImp f (advance st)
      parseBigTail f (.bin .imp a b) st
    | some (.sym "<--") => do
      let (b, st) ← parseImp f (advance st)
      parseBigTail f (.bin .imp b a) st
    | _ => .ok (a, st)
termination_by structural fuel

/-- `imp := disj (('⇒' | '⇐') imp)?`; the small implications associate to the
right. -/
def parseImp (fuel : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 => do
    let (a, st) ← parseLeft f 1 st
    match headTok st with
    | some (.sym "=>") => do
      let (b, st) ← parseImp f (advance st)
      .ok (.bin .imp a b, st)
    | some (.sym "<-") => do
      let (b, st) ← parseImp f (advance st)
      .ok (.bin .imp b a, st)
    | _ => .ok (a, st)
termination_by structural fuel

/-- The operand of the operators at level `lvl`. -/
def parseBelow (fuel : ℕ) (lvl : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    match lvl with
    | 1 => parseLeft f 2 st
    | 2 => parseNeg f st
    | 4 => parseLeft f 5 st
    | _ => parseUnary f st
termination_by structural fuel

/-- A left-associated chain of the operators at level `lvl`. -/
def parseLeft (fuel : ℕ) (lvl : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 => do
    let (a, st) ← parseBelow f lvl st
    parseLeftTail f lvl a st
termination_by structural fuel

/-- The rest of such a chain. `a ⊕ b` is `(a + b) mod n`, at the level of `+`. -/
def parseLeftTail (fuel : ℕ) (lvl : ℕ) (a : Exp) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    if lvl == 4 && headTok st == some (.sym "⊕") then
      match st.modulus with
      | some n => do
        let (b, st) ← parseBelow f lvl (advance st)
        parseLeftTail f lvl (.bin .mod (.bin .add a b) (.lit (.int n))) st
      | none => .error "⊕ needs a modulus: begin the program with ⊕ mod n, such as ⊕ mod 5"
    else
    match (headTok st).bind (leftOp lvl) with
    | some op => do
      let (b, st) ← parseBelow f lvl (advance st)
      parseLeftTail f lvl (.bin (st.numOp op) a b) st
    | none => .ok (a, st)
termination_by structural fuel

/-- `neg := 'not' neg | cmp`. -/
def parseNeg (fuel : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    match headTok st with
    | some (.word "not") => do
      let (a, st) ← parseNeg f (advance st)
      .ok (.un .not a, st)
    | _ => do
      let (a, st) ← parseLeft f 4 st
      match (headTok st).bind cmpOp with
      | some op => do
        let (b, st) ← parseLeft f 4 (advance st)
        .ok (.bin op a b, st)
      | none => .ok (a, st)
termination_by structural fuel

/-- `unary := ('-' | '¬' | '#' | 'even' | 'odd') unary | pow`, and `pow := app ('^' unary)?`. -/
def parseUnary (fuel : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    match headTok st with
    | some (.sym "-") => do let (a, st) ← parseUnary f (advance st); .ok (.un .neg a, st)
    | some (.sym "¬") => do let (a, st) ← parseUnary f (advance st); .ok (.un .not a, st)
    | some (.sym "#") => do let (a, st) ← parseUnary f (advance st); .ok (.un .len a, st)
    | _ =>
      match parityOp st with
      | some r => do
        let (a, st) ← parseUnary f (advance st)
        .ok (.bin .eq (.bin .mod a (.lit (.int 2))) (.lit (.int r)), st)
      | none => do
        let (a, st) ← parseApp f st
        match headTok st with
        | some (.sym "^") => do
          let (b, st) ← parseUnary f (advance st)
          .ok (.bin .pow a b, st)
        | _ => .ok (a, st)
termination_by structural fuel

/-- `app := ('log' | 'floor') app | atom atom*`. -/
def parseApp (fuel : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    match headTok st with
    | some (.word "log") => do let (a, st) ← parseApp f (advance st); .ok (.un .log a, st)
    | some (.word "floor") => do let (a, st) ← parseApp f (advance st); .ok (a.floor, st)
    | _ => do
      let (a, st) ← parseAtom f st
      parseAppTail f a st
termination_by structural fuel

/-- Juxtaposition: `a i j ...` indexes `a` by each atom in turn. -/
def parseAppTail (fuel : ℕ) (a : Exp) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    match headTok st with
    | some t =>
      if startsAtom st.procs t then do
        let (i, st) ← parseAtom f st
        parseAppTail f (.index a i) st
      else .ok (a, st)
    | none => .ok (a, st)
termination_by structural fuel

/-- The items of a list literal after its first, up to the closing `]`. -/
def parseItems (fuel : ℕ) (st : PS) : Except String ((List Exp) × PS) :=
  match fuel with
  | 0 => .error "list too long"
  | f + 1 =>
    match headTok st with
    | some (.sym ";") => do
      let (a, st) ← parseExp f (advance st)
      let (as, st) ← parseItems f st
      .ok (a :: as, st)
    | _ => do
      let st ← expectSym "]" st
      .ok ([], st)
termination_by structural fuel

/-- An atom. -/
def parseAtom (fuel : ℕ) (st : PS) : Except String (Exp × PS) :=
  match fuel with
  | 0 => .error "expression too long or too deeply nested"
  | f + 1 =>
    match st.toks with
    | .num k :: ts => .ok (.lit (.int k), st.at ts)
    | .real m e :: ts => .ok (.lit (st.decimal m e), st.at ts)
    | .word "true" :: ts => .ok (.lit (.bool true), st.at ts)
    | .word "false" :: ts => .ok (.lit (.bool false), st.at ts)
    | .sym "(" :: ts => do
      let (a, st) ← parseExp f (st.at ts)
      let st ← expectSym ")" st
      .ok (a, st)
    | .sym "[" :: .sym "]" :: ts => .ok (.nil, (st.at ts))
    | .sym "[" :: ts => do
      let (a, st) ← parseExp f (st.at ts)
      let (as, st) ← parseItems f st
      .ok (Exp.ofList (a :: as), st)
    | .word "if" :: ts => do
      let (c, st) ← parseExp f (st.at ts)
      let st ← expectWord "then" st
      let (a, st) ← parseExp f st
      let st ← expectWord "else" st
      let (b, st) ← parseExp f st
      let st ← expectWord "fi" st
      .ok (.cond c a b, st)
    | .word "rand" :: _ =>
      .error "rand may be used only as x:= rand n; for rand inside an expression, \
        assign it to a fresh variable first, as Section 5.7 does"
    | .sym "√" :: .word c :: ts =>
      match st.chans.find? (·.1 == c), st.chans.findIdx? (·.1 == c) with
      | some (_, M, r), some k =>
        -- in a network, the answer is in `#c.ready`, which a check sets first
        if st.net then
          match st.names.idxOf? ("#" ++ c ++ ".ready") with
          | some q => .ok (.var q, { st.at ts with pending := st.pending ++ [k] })
          | none => .error s!"√{c}: no variable for the answer"
        else .ok (check M r, st.at ts)
      | _, _ => .error s!"'{c}' is not a channel"
    | .word w :: ts =>
      match st.chans.find? (·.1 == w) with
      | some (_, M, r) => .ok (if st.net then .var M else message M r, st.at ts)
      | none => do
        let (x, st) ← parseName st
        .ok (.var x, st)
    | t :: _ => .error s!"expected an expression, found '{t.render}'"
    | [] => .error "expected an expression, found the end of the program"
termination_by structural fuel

end

/-! ### Lists of arguments, names and values -/

/-- The arguments of a call, after its `(`, up to the `)`. -/
def parseArgs (fuel : ℕ) (st : PS) : Except String (List Exp × PS) :=
  match fuel with
  | 0 => .error "too many arguments"
  | f + 1 => do
    let (a, st) ← parseExp f st
    match st.toks with
    | .sym "," :: ts => do
      let (as, st) ← parseArgs f (st.at ts)
      .ok (a :: as, st)
    | _ => do
      let st ← expectSym ")" st
      .ok ([a], st)
termination_by structural fuel

/-- The rest of the targets of a simultaneous assignment, after the first `,`, up
to the `:=`. -/
def parseNames (fuel : ℕ) (st : PS) : Except String (List ℕ × PS) :=
  match fuel with
  | 0 => .error "too many variables"
  | f + 1 => do
    let (x, st) ← parseName st
    match st.toks with
    | .sym "," :: ts => do
      let (xs, st) ← parseNames f (st.at ts)
      .ok (x :: xs, st)
    | _ => do
      let st ← expectSym ":=" st
      .ok ([x], st)
termination_by structural fuel

/-- The values of a simultaneous assignment. -/
def parseExps (fuel : ℕ) (st : PS) : Except String (List Exp × PS) :=
  match fuel with
  | 0 => .error "too many values"
  | f + 1 => do
    let (e, st) ← parseExp f st
    match st.toks with
    | .sym "," :: ts => do
      let (es, st) ← parseExps f (st.at ts)
      .ok (e :: es, st)
    | _ => .ok ([e], st)
termination_by structural fuel

/-! ### Loops, compiled to refinements -/

/-- An item of the body of an exit-loop, before it is compiled: a statement, an
exit, an `if` whose branches may exit, or an inner loop. -/
inductive Raw where
  /-- A statement. -/
  | stmt (p : PB)
  /-- `exit n when c`. -/
  | exit (n : ℕ) (c : Exp)
  /-- `if c then t else e fi` in a loop body; `jumps` says whether it contains
  an exit or a loop, so that it must be compiled with the rest of the body. -/
  | ifr (jumps : Bool) (c : Exp) (t e : List Raw)
  /-- `do body od`. -/
  | loop (body : List Raw)

/-- Whether an item exits or loops. -/
def Raw.jumps : Raw → Bool
  | .stmt _ => false
  | .ifr j _ _ _ => j
  | _ => true

/-- Compile the rest of a loop body. `K` is what follows the body — the call
that repeats the loop — or nothing at the top of a plain `if`; `E` lists what
`exit 1`, `exit 2`, ... continue with. Each loop becomes a fresh specification
refined by its compiled body, and is itself a call of it. -/
def compile (fuel : ℕ) (items : List Raw) (K : Option PB) (E : List PB) (st : PS) :
    Except String (PB × PS) :=
  match fuel with
  | 0 => .error "loop too long or too deeply nested"
  | f + 1 =>
    match items with
    | [] => .ok (K.getD PB.ok, st)
    | [.stmt p] =>
      match K with
      | none => .ok (p, st)
      | some k => .ok (PB.seq p k, st)
    | .stmt p :: rest => do
      let (q, st) ← compile f rest K E st
      .ok (PB.seq p q, st)
    | .exit n c :: rest =>
      match E[n - 1]? with
      | some target =>
        if n = 0 then .error "there is no 'exit 0'" else do
        let (q, st) ← compile f rest K E st
        .ok (PB.ifThen c target q, st)
      | none => .error s!"'exit {n}' leaves more loops than there are"
    | .ifr jumps c t e :: rest =>
      if jumps then do
        let (pt, st) ← compile f (t ++ rest) K E st
        let (pe, st) ← compile f (e ++ rest) K E st
        .ok (PB.ifThen c pt pe, st)
      else do
        let (pt, st) ← compile f t none [] st
        let (pe, st) ← compile f e none [] st
        compile f (.stmt (PB.ifThen c pt pe) :: rest) K E st
    | .loop body :: rest => do
      let (after, st) ← compile f rest K E st
      let (k, st) := newProc "do" st
      let (b, st) ← compile f body (some (PB.call k)) (after :: E) st
      .ok (PB.call k, st.define k b)

/-! ### Programs -/

/-- The tokens that close an enclosing block, so that a trailing `.` is allowed. -/
private def endsBlock : Toks → Bool
  | [] => true
  | .word "else" :: _ => true
  | .word "fi" :: _ => true
  | .word "od" :: _ => true
  | .word "end" :: _ => true
  | .sym ")" :: _ => true
  | .word _ :: .sym "<==" :: _ => true
  | .word _ :: .sym "(" :: ts => (scanParams ts).isSome
  | .spec _ :: .sym "<==" :: _ => true
  | _ => false

/-- The tokens after a `(` has been read, from its `)` on. -/
def dropArgs : ℕ → Toks → Toks
  | _, [] => []
  | d, .sym "(" :: ts => dropArgs (d + 1) ts
  | 0, .sym ")" :: ts => ts
  | d + 1, .sym ")" :: ts => dropArgs d ts
  | d, _ :: ts => dropArgs d ts

/-- Whether a statement ends here, so that a lone name before is a call. -/
private def endsStmt (procs : List String) : Toks → Bool
  | .sym s :: _ => s == "." || s == "||" || s == ")"
  | .spec _ :: _ => true
  | .word w :: ts => w == "or" || procs.contains w || endsBlock (.word w :: ts)
  | ts => ts.isEmpty

/-- Whether what follows a name makes it a call, `P`, `P(e, f)` or `P i`. -/
private def endsCall (procs : List String) : Toks → Bool
  | .sym "(" :: ts => endsStmt procs (dropArgs 0 ts)
  | t :: ts => endsStmt procs (t :: ts) || (startsAtom procs t && endsStmt procs ts)
  | [] => true

/-- What to say of a call of a specification that nothing refines. -/
def unrefined (w : String) : String :=
  s!"the specification '{w}' is called, but it has no refinement: add '{w} ⇐ ...'"

mutual

/-- `program := choice ('.' choice)* '.'?`, built to the right. -/
def parseProg (fuel : ℕ) (st : PS) : Except String (PB × PS) :=
  match fuel with
  | 0 => .error "program too long or too deeply nested"
  | f + 1 => do
    let (p, st) ← parsePar f st
    match st.toks with
    | .sym "." :: ts₁ =>
      if endsBlock ts₁ then .ok (p, st.at ts₁)
      else do
        let (q, st) ← parseProg f (st.at ts₁)
        .ok (PB.seq p q, st)
    | _ => .ok (p, st)
termination_by structural fuel

/-- `par := choice ('||' choice)*`: concurrent composition, which binds tighter
than `.` and looser than `or`. Which variables belong to which process is
settled when the whole file has been read (`resolvePar`). -/
def parsePar (fuel : ℕ) (st : PS) : Except String (PB × PS) :=
  match fuel with
  | 0 => .error "program too long or too deeply nested"
  | f + 1 => do
    let (p, st) ← parseChoice f st
    match st.toks with
    | .sym "||" :: ts₁ => do
      let (q, st) ← parsePar f (st.at ts₁)
      .ok (PB.par p q, st)
    | _ => .ok (p, st)
termination_by structural fuel

/-- `choice := statement ('or' statement)*`. -/
def parseChoice (fuel : ℕ) (st : PS) : Except String (PB × PS) :=
  match fuel with
  | 0 => .error "program too long or too deeply nested"
  | f + 1 => do
    let (p, st) ← parseStmt f st
    match st.toks with
    | .word "or" :: ts₁ => do
      let (q, st) ← parseChoice f (st.at ts₁)
      .ok (PB.choice p q, st)
    | _ => .ok (p, st)
termination_by structural fuel

/-- The indices of an assignment's target, up to the `:=`. -/
def parseTarget (fuel : ℕ) (st : PS) : Except String (List Exp × PS) :=
  match fuel with
  | 0 => .error "assignment target too long"
  | f + 1 =>
    match st.toks with
    | .sym ":=" :: ts => .ok ([], st.at ts)
    | _ => do
      let (i, st) ← parseAtom f st
      let (is, st) ← parseTarget f st
      .ok (i :: is, st)
termination_by structural fuel

/-- `body := item ('.' item)* '.'?`, the body of an exit-loop or of an `if` in
one, up to the word that closes it. -/
def parseBody (fuel : ℕ) (st : PS) : Except String (List Raw × PS) :=
  match fuel with
  | 0 => .error "loop body too long or too deeply nested"
  | f + 1 => do
    let (r, st) ← parseItem f st
    -- the checks an `exit when` or an `if` needs, first
    let (cs, st) := st.takePending
    let pre : List Raw := match cs with
      | [] => []
      | _ => [.stmt (st.checksThen cs PB.ok)]
    match st.toks with
    | .sym "." :: ts₁ =>
      if endsBlock ts₁ then .ok (pre ++ [r], st.at ts₁)
      else do
        let (rs, st) ← parseBody f (st.at ts₁)
        .ok (pre ++ r :: rs, st)
    | _ => .ok (pre ++ [r], st)
termination_by structural fuel

/-- An item of a loop body. -/
def parseItem (fuel : ℕ) (st : PS) : Except String (Raw × PS) :=
  match fuel with
  | 0 => .error "loop body too long or too deeply nested"
  | f + 1 =>
    match st.toks with
    | .word "exit" :: ts =>
      let (n, ts) := match ts with
        | .num k :: ts => (k.toNat, ts)
        | ts => (1, ts)
      match ts with
      | .word "when" :: ts => do
        let (c, st) ← parseExp f (st.at ts)
        .ok (.exit n c, st)
      | ts => .ok (.exit n (.lit (.bool true)), st.at ts)
    | .word "if" :: ts => do
      let st₀ := st
      let (c, st) ← parseExp f (st.at ts)
      match c.quotient? with
      | some _ => do
        -- a probabilistic `if`, which may not exit: read it as a statement
        let (p, st) ← parseStmt f st₀
        .ok (.stmt p, st)
      | _ => do
        -- the condition's checks go before the `if`, not into its branches
        let (cs, st) := st.takePending
        let st ← expectWord "then" st
        let (t, st) ← parseBody f st
        match st.toks with
        | .word "else" :: ts => do
          let (e, st) ← parseBody f (st.at ts)
          let st ← expectWord "fi" st
          .ok (.ifr ((t ++ e).any Raw.jumps) c t e, { st with pending := cs })
        | _ => do
          let st ← expectWord "fi" st
          .ok (.ifr (t.any Raw.jumps) c t [.stmt PB.ok], { st with pending := cs })
    | .word "do" :: ts => do
      let (b, st) ← parseBody f (st.at ts)
      let st ← expectWord "od" st
      .ok (.loop b, st)
    | _ => do
      let (p, st) ← parsePar f st
      .ok (.stmt p, st)
termination_by structural fuel

/-- A single statement. -/
def parseStmt (fuel : ℕ) (st : PS) : Except String (PB × PS) :=
  match fuel with
  | 0 => .error "program too long or too deeply nested"
  | f + 1 =>
    match st.toks with
    | .word "ok" :: ts => .ok (PB.ok, st.at ts)
    | .word "tick" :: ts => .ok (PB.of .tick .tick fun _ => rfl, st.at ts)
    | .word "ensure" :: ts => do
      let (c, st) ← parseExp f (st.at ts)
      .ok (st.withChecks (PB.of (ensure c) (.ensure c) fun _ => rfl))
    | .word "assert" :: ts => do
      let (c, st) ← parseExp f (st.at ts)
      .ok (st.withChecks (PB.no (assert c) "'assert'"))
    | .word "if" :: ts => do
      let (c, st) ← parseExp f (st.at ts)
      -- `if a/b then`: a probabilistic choice, `P` with probability `a/b`
      let (c, d) := match c.quotient? with
        | some (a, b) => (a, some b)
        | none => (c, none)
      let (cs, st) := st.takePending
      let st ← expectWord "then" st
      let (p, st) ← parseProg f st
      let (q, st) ← match st.toks with
        | .word "else" :: ts => do
          let (q, st) ← parseProg f (st.at ts)
          let st ← expectWord "fi" st
          .ok (q, st)
        | _ => do
          let st ← expectWord "fi" st
          .ok (PB.ok, st)
      match d with
      | some d => .ok (st.checksThen cs (PB.prob c d p q), st)
      | none => .ok (st.checksThen cs (PB.ifThen c p q), st)
    | .word "while" :: ts => do
      let (c, st) ← parseExp f (st.at ts)
      let (cs, st) := st.takePending
      let st ← expectWord "do" st
      let (p, st) ← parseProg f st
      let st ← expectWord "od" st
      -- checked before the loop, and again after each round
      .ok (st.checksThen cs (PB.loop c (st.thenChecks cs p)), st)
    | .word "do" :: ts => do
      let (b, st) ← parseBody f (st.at ts)
      let st ← expectWord "od" st
      compile f [.loop b] none [] st
    | .word "for" :: ts => do
      let (i, st) ← parseName (st.at ts)
      let st ← expectSym ":=" st
      let (m, st) ← parseExp f st
      let st ← expectSym ";.." st
      let (n, st) ← parseExp f st
      let (cs, st) := st.takePending
      let st ← expectWord "do" st
      let (body, st) ← parseProg f st
      let st ← expectWord "od" st
      if assigns i body.p then
        .error s!"the body of a for-loop may not assign its index '{st.names.getD i "?"}'"
      else
        let (hi, st) := newHidden st
        let (k, st) := newProc "for" st
        let step : PB := PB.seq body
          (PB.seq (PB.assign i (.bin .add (.var i) (.lit (.int 1)))) (PB.call k))
        let st := st.define k (PB.ifThen (.bin .lt (.var i) (.var hi)) step PB.ok)
        .ok (st.checksThen cs (PB.declare hi n (PB.declare i m (PB.call k))), st)
    | .word c :: .sym "!" :: ts =>
      match st.chans.find? (·.1 == c), st.chans.findIdx? (·.1 == c) with
      | some (_, M, r), some k => do
        let (e, st) ← parseExp f (st.at ts)
        .ok (st.withChecks (if st.net then PB.of (netSend r e) (.send k e)
            (fun h => by simp [Stmt.commFree] at h)
          else PB.no (output M e) "a channel outside a network"))
      | _, _ => .error s!"'{c}' is not a channel"
    | .word c :: .sym "?" :: ts =>
      match st.chans.find? (·.1 == c), st.chans.findIdx? (·.1 == c) with
      | some (_, M, r), some k =>
        .ok (if st.net then PB.of (netRecv M) (.recv k M) (fun h => by simp [Stmt.commFree] at h)
          else PB.no (input M r) "a channel outside a network", st.at ts)
      | _, _ => .error s!"'{c}' is not a channel"
    | .word "exit" :: _ =>
      .error "'exit' is allowed only in a do-loop, and not inside a while-loop, a scope or a choice"
    | .word "new" :: ts => do
      let (x, st) ← parseName (st.at ts)
      let st ← expectSym ":=" st
      let (e, st) ← parseExp f st
      let (cs, st) := st.takePending
      let st ← expectWord "in" st
      let (p, st) ← parseProg f st
      let st ← expectWord "end" st
      .ok (st.checksThen cs (st.declaring x e p), st)
    | .sym "(" :: ts => do
      let (p, st) ← parseProg f (st.at ts)
      let st ← expectSym ")" st
      .ok (p, st)
    | .spec w :: ts =>
      match st.procs.idxOf? w with
      | some k => .ok (PB.call k, st.at ts)
      | none => .error (unrefined w)
    | .word w :: ts =>
      match st.procs.idxOf? w with
      | some k =>
        match st.params.getD k [], ts with
        | [], .sym "(" :: _ => .error s!"'{w}' takes no arguments"
        | [], ts => .ok (PB.call k, st.at ts)
        | ps, .sym "(" :: ts => do
          let (args, st) ← parseArgs f (st.at ts)
          if args.length != ps.length then
            .error s!"'{w}' takes {plural ps.length "argument"}, not {args.length}"
          else
            let (p, st) := callWith k ps args st
            .ok (st.withChecks p)
        | [p], t :: _ =>
          -- `P i`: the argument is one atom
          let st := st.at ts
          if startsAtom st.procs t then do
            let (a, st) ← parseAtom f st
            let (b, st) := callWith k [p] [a] st
            .ok (st.withChecks b)
          else .error s!"'{w}' takes 1 argument"
        | ps, _ => .error s!"'{w}' takes {plural ps.length "argument"}"
      | none => do
        let (x, st) ← parseName st
        if endsCall st.procs st.toks then .error (unrefined w) else
        match st.toks with
        | .sym "," :: ts => do
          let (xs, st) ← parseNames f (st.at ts)
          let (es, st) ← parseExps f st
          let xs := x :: xs
          if es.length != xs.length then
            .error s!"{plural xs.length "variable"} cannot be assigned {plural es.length "value"}"
          else if !xs.Nodup then .error "a variable is assigned twice at once"
          else
            let (p, st) := assignAll xs es st
            .ok (st.withChecks (st.listing xs [] p))
        | .sym ":=" :: .word "rand" :: ts => do
          let (e, st) ← parseAtom f (st.at ts)
          let (hn, st) := newHidden st
          let (hi, st) := newHidden st
          let (k, st) := newProc "rand" st
          let st := st.define k (PB.of (randBody k x hn hi) (randStmt k x hn hi) fun _ => rfl)
          .ok (st.withChecks (st.listing [x] [] (PB.declare hn e (PB.declare hi (.lit (.int 0)) (PB.call k)))))
        | _ => do
          let (idx, st) ← parseTarget f st
          let (e, st) ← parseExp f st
          let st := if idx.isEmpty then st else { st with indexed := x :: st.indexed }
          .ok (st.withChecks (st.listing [x] idx (storeAt x idx e)))
    | t :: _ => .error s!"expected a statement, found '{t.render}'"
    | [] => .error "expected a statement, found the end of the program"
termination_by structural fuel

end

/-- The indices of an item: the atoms after its name. -/
def parseIndices (fuel : ℕ) (st : PS) : Except String (List Exp × PS) :=
  match fuel with
  | 0 => .error "too many indices"
  | f + 1 =>
    if (st.toks.head?.map (startsAtom st.procs)).getD false then do
      let (i, st) ← parseAtom f st
      let (is, st) ← parseIndices f st
      .ok (i :: is, st)
    else .ok ([], st)
termination_by structural fuel

/-- The items an open action uses or assigns, after the `(`, up to the `)`. -/
def parseActionItems (fuel : ℕ) (st : PS) : Except String (List (ℕ × List Exp) × PS) :=
  match fuel with
  | 0 => .error "too many variables"
  | f + 1 => do
    let (x, st) ← parseName st
    let (idx, st) ← parseIndices f st
    match st.toks with
    | .sym "," :: ts => do
      let (vs, st) ← parseActionItems f (st.at ts)
      .ok ((x, idx) :: vs, st)
    | _ => do
      let st ← expectSym ")" st
      .ok ([(x, idx)], st)
termination_by structural fuel

/-- What follows `P ⇐ open`: any number of `uses (...)` and `assigns (...)`. -/
def parseAction (fuel : ℕ) (a : Action) (st : PS) : Except String (Action × PS) :=
  match fuel with
  | 0 => .error "too many variables"
  | f + 1 =>
    match st.toks with
    | .word w :: .sym "(" :: ts =>
      if w == "uses" && !st.procs.contains w then do
        let (vs, st) ← parseActionItems f (st.at ts)
        parseAction f { a with uses := a.uses ++ vs } st
      else if w == "assigns" && !st.procs.contains w then do
        let (vs, st) ← parseActionItems f (st.at ts)
        parseAction f { a with assigns := a.assigns ++ vs } st
      else .ok (a, st)
    | .word w :: _ =>
      -- `uses x`: without parentheses, the end of the list would not be clear
      if (w == "uses" || w == "assigns") && !st.procs.contains w &&
          !(st.toks.tail.head?.map fun t => t == .sym ":=" || t == .sym ",").getD true then
        .error s!"after 'open', '{w}' needs its variables in parentheses: {w} (x, y)"
      else .ok (a, st)
    | _ => .ok (a, st)
termination_by structural fuel

/-- The body of the refinement of specification `k`: a program, or an open action and
what may follow it. -/
def parseRefinement (fuel : ℕ) (k : ℕ) (st : PS) : Except String (PB × PS) :=
  match st.toks with
  | .word "open" :: ts =>
    if st.opens then do
      let ts := if ts.head? == some openMark then ts.tail else ts
      let (a, st) ← parseAction fuel ⟨k, st.params.getD k [], [], []⟩ (st.at ts)
      let indexed := (a.assigns.filter (!·.2.isEmpty)).map (·.1)
      let st := { st with indexed := indexed ++ st.indexed, actions := st.actions ++ [a] }
      let (p, st) := st.withChecks (st.touch a.assigns)
      match st.toks with
      | .sym "." :: ts =>
        if endsBlock ts then .ok (p, st.at ts)
        else do
          let (q, st) ← parseProg fuel (st.at ts)
          .ok (if a.assigns.isEmpty then q else PB.seq p q, st)
      | _ => .ok (p, st)
    else if st.procs.contains "open" || isTarget st.procs 0 ts ||
        (match ts with | .sym s :: _ => s != "." | _ => false) then parseProg fuel st
    else .error s!"'{st.procs.getD k "?"} ⇐ open' leaves a specification open only when the \
      program does not use 'open' as a name"
  | _ => parseProg fuel st

/-- `file := (name '⇐' (program | open) | spec '⇐' program | program)*`, with at most one
main program. -/
def parseFile (fuel : ℕ) (main : Option PB) (st : PS) : Except String (Option PB × PS) :=
  match fuel with
  | 0 => .error "program too long"
  | f + 1 =>
    match st.toks with
    | [] => .ok (main, st)
    | .word w :: ts =>
      match st.procs.idxOf? w, (match ts with
          | .sym "<==" :: ts => some ts
          | .sym "(" :: ts => (scanParams ts).map (·.2)
          | _ => none) with
      | some k, some ts =>
        if st.bodies.any (·.1 == k) then .error s!"'{w}' is defined twice"
        else do
          let (b, st) ← parseRefinement f k (st.at ts)
          match (st.params.getD k []).find? (assigns · b.p) with
          | some x => .error s!"'{w}' may not assign its parameter '{st.names.getD x "?"}'"
          | none => parseFile f main (st.define k b)
      | _, _ =>
        match main with
        | some _ => .error s!"unexpected '{w}' after the end of the program"
        | none => do
          let (p, st) ← parseProg f st
          parseFile f (some p) st
    | .spec w :: .sym "<==" :: ts =>
      match st.procs.idxOf? w with
      | none => .error (unrefined w)
      | some k =>
        if st.bodies.any (·.1 == k) then .error s!"'{w}' is defined twice"
        else if st.opens && ts.head? == some (.word "open") then
          .error s!"'{w}' says what it does: only a name can be left open"
        else do
          let (b, st) ← parseProg f (st.at ts)
          parseFile f main (st.define k b)
    | t :: _ =>
      match main with
      | some _ => .error s!"unexpected '{t.render}' after the end of the program"
      | none => do
        let (p, st) ← parseProg f st
        parseFile f (some p) st
termination_by structural fuel

/-! ### Who owns what in a concurrent composition -/

/-- The variables a program may assign, given those each specification may. A
local declaration hides its own variable. -/
def assigned (procW : ℕ → List ℕ) : P → List ℕ
  | .assign x _ => [x]
  | .seq p q => assigned procW p ++ assigned procW q
  | .cond _ p q => assigned procW p ++ assigned procW q
  | .or p q => assigned procW p ++ assigned procW q
  | .prob _ p q => assigned procW p ++ assigned procW q
  | .par _ p q => assigned procW p ++ assigned procW q
  | .whileDo _ p => assigned procW p
  | .newLocal x _ p => (assigned procW p).filter (· != x)
  | .call k => procW k
  | _ => []

/-- What each specification may assign, through the calls it makes: the least
solution, by iteration from nothing. -/
def procWrites (bodies : List (ℕ × P)) : ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | 0, w => w
  | f + 1, w =>
    let look := fun k => (w.lookup k).getD []
    let w' := bodies.map fun (k, b) => (k, (assigned look b).eraseDups)
    if w' == w then w else procWrites bodies f w'

/-- An array that both processes of a `||` assign, with its hidden variables. -/
structure SharedArray where
  /-- The array. -/
  array : ℕ
  /-- The items assigned so far. -/
  items : ℕ
  /-- The items assigned before the `||`. -/
  before : ℕ
  /-- The second process's array. -/
  other : ℕ
  /-- The items the second process assigned. -/
  otherItems : ℕ

/-- The shared arrays of a program, and what to do when two processes assign the
same item. -/
structure Sharing where
  /-- The arrays. -/
  arrays : List SharedArray := []
  /-- The hidden variable that keeps the first item two processes both assigned,
  as the array and the path. -/
  clash : ℕ := 0
  /-- The second process's `clash`. -/
  otherClash : ℕ := 0
  /-- Whether to go on after a clash, to say what it was (`parseExplaining`). -/
  explain : Bool := false

/-- `P||Q` when both assign items of the arrays `xs`. `Q` ends by copying its
arrays to hidden variables, and everything else is the ordinary `||` with `own`.
After it, each array is `P`'s with the items that `Q` assigned taken from `Q`'s. An item
that both assigned is a clash: the book's `P∧Q` then gives one variable two
final values, and there is no poststate. -/
def sharePar (sh : Sharing) (xs : List SharedArray) (own : ℕ → Bool) (p q : P) : P :=
  let clear : P → P := fun r => xs.foldr (fun x r => .seq (.assign x.items fun _ => .list []) r) r
  let copy : P := xs.foldr (fun x r => .seq (.assign x.other (· x.array))
    (.seq (.assign x.otherItems (· x.items)) r)) (.assign sh.otherClash (· sh.clash))
  let keep : (St → Value) → P := fun f =>
    .assign sh.clash fun s => if (s sh.clash).toList.isEmpty then f s else s sh.clash
  let join : P := xs.foldr (fun x r =>
    .seq (keep fun s => match commonItem (s x.items) (s x.otherItems) with
      | some i => .list [.int x.array, i]
      | none => .list [])
    (.seq (.assign x.array fun s => takeItems (s x.array) (s x.other) (s x.otherItems))
    (.seq (.assign x.items fun s => .list
      ((s x.before).toList ++ (s x.items).toList ++ (s x.otherItems).toList).eraseDups) r)))
    (if sh.explain then .ok else .ensure fun s => (s sh.clash).toList.isEmpty)
  let body : P := .seq (.par own (clear p) (clear (.seq q copy)))
    (.seq (keep (· sh.otherClash)) join)
  xs.foldr (fun x r => .newLocal x.before (· x.items) (.newLocal x.other (fun _ => .int 0)
    (.newLocal x.otherItems (fun _ => .list []) r)))
    (.newLocal sh.otherClash (fun _ => .list []) body)

/-- The message for a variable that both processes of a `||` assign. -/
def bothAssign (names : List String) (x : ℕ) : String :=
  let w := names.getD x "?"
  if w.startsWith "#" && w.endsWith ".read" then
    s!"both processes of a || input from channel {(w.drop 1).dropEnd 5}"
  else s!"both processes of a || assign {w}"

/-- Settle each `||`: a process owns the variables it may assign, and the two
processes may not both assign one, except items of a shared array. -/
def resolvePar (sh : Sharing) (procW : ℕ → List ℕ) (names : List String) : P → Except String P
  | .par _ p q => do
    let p ← resolvePar sh procW names p
    let q ← resolvePar sh procW names q
    let a := assigned procW p
    let b := assigned procW q
    let xs := sh.arrays.filter fun x => a.contains x.array && b.contains x.array
    let hidden := sh.clash :: xs.flatMap fun x => [x.array, x.items]
    if !sh.arrays.isEmpty && a.any (fun x => b.contains x && hidden.contains x) &&
        !a.any (fun x => b.contains x && !hidden.contains x) then
      .ok (sharePar sh xs (fun x => a.contains x || hidden.contains x) p q)
    else
    match a.find? fun x => b.contains x && (sh.arrays.isEmpty || !hidden.contains x) with
    | some x => .error (bothAssign names x)
    | none => .ok (.par (fun x => a.contains x) p q)
  | .seq p q => do .ok (.seq (← resolvePar sh procW names p) (← resolvePar sh procW names q))
  | .cond c p q => do .ok (.cond c (← resolvePar sh procW names p) (← resolvePar sh procW names q))
  | .or p q => do .ok (.or (← resolvePar sh procW names p) (← resolvePar sh procW names q))
  | .prob r p q => do .ok (.prob r (← resolvePar sh procW names p) (← resolvePar sh procW names q))
  | .whileDo c p => do .ok (.whileDo c (← resolvePar sh procW names p))
  | .newLocal x e p => do .ok (.newLocal x e (← resolvePar sh procW names p))
  | p => .ok p

/-- The variables that both processes of some `||` of a program may assign. -/
def overlaps (procW : ℕ → List ℕ) : P → List ℕ
  | .par _ p q => (assigned procW p).filter (assigned procW q).contains ++
      overlaps procW p ++ overlaps procW q
  | .seq p q | .cond _ p q | .or p q | .prob _ p q => overlaps procW p ++ overlaps procW q
  | .whileDo _ p | .newLocal _ _ p => overlaps procW p
  | _ => []

/-- The variables that two processes of a network, the outer `||`s of its main
program, may both assign. -/
def processOverlaps (procW : ℕ → List ℕ) : P → List ℕ
  | .par _ p q => (assigned procW p).filter (assigned procW q).contains ++
      processOverlaps procW p ++ processOverlaps procW q
  | _ => []

/-- Settle the outer `||`s of a network's main program, whose processes each have
their own store. Two of them may assign items of one of the arrays `free`: which
items is known only when they have run (`parseNetwork`). Every other variable has
one owner, and a `||` inside a process is settled as `resolvePar` does. -/
def resolveProcesses (free : List ℕ) (procW : ℕ → List ℕ) (names : List String) : P → Except String P
  | .par _ p q => do
    let p ← resolveProcesses free procW names p
    let q ← resolveProcesses free procW names q
    let a := assigned procW p
    let b := assigned procW q
    match a.find? fun x => b.contains x && !free.contains x with
    | some x => .error (bothAssign names x)
    | none => .ok (.par (fun x => a.contains x) p q)
  | p => resolvePar {} procW names p

/-- Settle every `||` of a parsed file. In a network, `free` has the variables that
are arrays with an item assigned somewhere (`resolveProcesses`). -/
def resolveProgram (prog : Program) (sh : Sharing := {}) (free : Option (List ℕ) := none) :
    Except String Program := do
  let w := procWrites prog.defs (prog.defs.length * (prog.names.length + 1) + 1) []
  let look := fun k => (w.lookup k).getD []
  let main ← match free with
    | some free => resolveProcesses free look prog.names prog.main
    | none => resolvePar sh look prog.names prog.main
  let defs ← prog.defs.mapM fun (k, b) => do .ok (k, ← resolvePar sh look prog.names b)
  .ok ⟨main, defs, prog.names, prog.procs⟩

/-- The parameters of the definitions, interned as variables. -/
def internParams : List (String × List String) → List String → List String × List (List ℕ)
  | [], names => (names, [])
  | (_, ps) :: defs, names =>
    let (xs, names) := internAll ps names
    let (names, rest) := internParams defs names
    (names, xs :: rest)
where
  /-- Intern each of a list of names. -/
  internAll : List String → List String → List ℕ × List String
    | [], names => ([], names)
    | p :: ps, names =>
      let (x, names) := intern p names
      let (xs, names) := internAll ps names
      (x :: xs, names)

/-- The channels, each with its script variable, which has the channel's name,
and a hidden read cursor. -/
def internChans : List String → List String → List String × List (String × ℕ × ℕ)
  | [], names => (names, [])
  | c :: cs, names =>
    let (M, names) := intern c names
    let (r, names) := intern ("#" ++ c ++ ".read") names
    let (names, rest) := internChans cs names
    (names, (c, M, r) :: rest)

/-- Read a whole token list, starting from a table of variable names already in
use, as a network of processes if `net`: the main program, if there is one, and
the parser's final state. The fuel is read off its length. `shared` are the arrays
whose assigned items are to be listed; `float` is `PS.float`. -/
def parseToksRaw (net : Bool) (names : List String) (ts : Toks) (shared : List (ℕ × ℕ) := [])
    (float : Bool := false) :
    Except String (Option PB × PS) :=
  let defs := scanDefs (ts.length + 1) ts []
  let procs := defs.map (·.1)
  let (names, params) := internParams defs names
  let chanNames := scanChans ts []
  let (names, chans) := internChans chanNames names
  -- `#c.ready` keeps a network's answer to `√c`
  let names := names ++ (chanNames.map (fun c => "#" ++ c ++ ".ready")).filter (!names.contains ·)
  -- a keyword names nothing: not a specification, a parameter or a channel
  match (procs ++ defs.flatMap (·.2) ++ chanNames).find? isKeyword, procs.find? names.contains, chanNames.find? procs.contains with
  | some w, _, _ => .error s!"the keyword '{w}' cannot be used as a name"
  | none, some w, _ => .error s!"'{w}' names a variable, a parameter or a channel, not a specification"
  | none, none, some w => .error s!"'{w}' is both a channel and a specification"
  | none, none, none => do
    let (modulus, rest) ← parseModulus ts
    let opens := opensActions names procs ts
    let rest := if opens then rest else rest.filter (· != openMark)
    parseFile (8 * ts.length + 32) none ⟨rest, names, procs, [], params, chans, net || isNet chans ts, [], shared, [],
      parityOps names procs ts, float, modulus, opens, []⟩

/-- The program of a parsed file, its `||`s not settled yet. -/
def fileProgram (main : Option PB) (st : PS) : Except String Program :=
  let defs := st.bodies.map fun (k, b) => (k, b.p)
  match main with
  | some p => .ok ⟨p.p, defs, st.names, st.procs⟩
  | none => if st.procs.isEmpty then .error "the program is empty" else .ok ⟨.call 0, defs, st.names, st.procs⟩

/-- The arrays that both processes of some `||` assign, when they do so by items. -/
def sharedArrays (prog : Program) (indexed : List ℕ) : List ℕ :=
  let w := procWrites prog.defs (prog.defs.length * (prog.names.length + 1) + 1) []
  let look := fun k => (w.lookup k).getD []
  ((prog.main :: prog.defs.map (·.2)).flatMap (overlaps look)).eraseDups.filter indexed.contains

/-- Hidden variables for shared arrays: each array's, and the clash's. -/
def shareNames (explain : Bool) : List ℕ → List String → List String × Sharing
  | [], names =>
    let (clash, names) := intern "#clash" names
    let (otherClash, names) := intern "#clash.other" names
    (names, ⟨[], clash, otherClash, explain⟩)
  | x :: xs, names =>
    let w := "#" ++ names.getD x "?"
    let (items, names) := intern (w ++ ".items") names
    let (before, names) := intern (w ++ ".before") names
    let (other, names) := intern (w ++ ".other") names
    let (otherItems, names) := intern (w ++ ".otherItems") names
    let (names, sh) := shareNames explain xs names
    (names, { sh with arrays := ⟨x, items, before, other, otherItems⟩ :: sh.arrays })

/-- Read a token list that is not a network. When two processes assign items of
one array, it is read again with the assigned items listed (`sharePar`): the
names found by the first reading keep their variables. -/
def parseSharing (explain : Bool) (names : List String) (ts : Toks) (float : Bool := false) :
    Except String Program := do
  let (main, st) ← parseToksRaw false names ts (float := float)
  let prog ← fileProgram main st
  match if st.net then [] else sharedArrays prog st.indexed with
  | [] => resolveProgram prog
  | xs =>
    let (names, sh) := shareNames explain xs st.names
    let (main, st) ← parseToksRaw false names ts (sh.arrays.map fun x => (x.array, x.items)) float
    let prog ← resolveProgram (← fileProgram main st) sh
    -- The hidden variables end as they began, so that equal results are equal states.
    let hidden := sh.arrays.map (·.items) ++ if explain then [] else [sh.clash]
    .ok { prog with main := hidden.foldr (fun x p => .newLocal x (fun _ => .list []) p) prog.main }

/-- Parse a whole token list, starting from a table of variable names already in
use, as a network of processes if `net`. In a network each process has its own
variables, and two may assign items of one array, each in its own copy
(`parseNetwork`). With `float`, numbers are b4's (`PS.float`). -/
def parseToksMode (net : Bool) (names : List String) (ts : Toks) (float : Bool := false) :
    Except String Program :=
  match net with
  | false => parseSharing false names ts float
  | true =>
  match parseToksRaw true names ts (float := float) with
  | .error e => .error e
  | .ok (some p, st) =>
    resolveProgram ⟨p.p, st.bodies.map fun (k, b) => (k, b.p), st.names, st.procs⟩ {} (some st.indexed)
  | .ok (none, st) =>
    match st.procs with
    | [] => .error "the program is empty"
    | _ :: _ =>
      resolveProgram ⟨.call 0, st.bodies.map fun (k, b) => (k, b.p), st.names, st.procs⟩ {} (some st.indexed)

/-- What the b4 compiler makes of a program (`CompileB4.Stmt`): its processes'
statements (one, unless it is a `||`), the named statements, the variables and
the channels. -/
structure Shadow where
  /-- The processes. -/
  procs : List Stmt
  /-- The named statements: the specifications, and the loops'. -/
  defs : List (ℕ × Stmt)
  /-- The variables: variable `k` is written `names[k]`. -/
  names : List String
  /-- The channels: name, variable, cursor variable. -/
  chans : List (String × ℕ × ℕ)

/-- Read a whole token list for the b4 compiler, its channels marks of a network
(`Network`). Each named statement must be one the compiler takes, as must the main
program, which may be a `||` of processes. Its numbers are b4's (`PS.float`). -/
def parseToksShadow (names : List String) (ts : Toks) : Except String Shadow := do
  let (main, st) ← parseToksRaw true names ts (float := true)
  let procs ← match main with
    | some p => p.s
    | none => if st.procs.isEmpty then throw "the program is empty" else .ok [.call 0]
  let defs ← st.bodies.mapM fun (k, b) => do
    match b.one with
    | .ok s => .ok (k, s)
    | .error e => throw s!"in {st.procs.getD k "?"}: {e}"
  .ok ⟨procs, defs, st.names, st.chans⟩

/-! ### The shadow statements are the program -/

/-- Settling the `||`s leaves a program without any alone. -/
theorem resolvePar_toProg (w : ℕ → List ℕ) (names : List String) :
    ∀ s : Stmt, resolvePar {} w names s.toProg = .ok s.toProg := by
  intro s
  induction s with
  | seq p q ihp ihq => simp [Stmt.toProg, resolvePar, ihp, ihq, bind, Except.bind, pure, Except.pure]
  | cond c p q ihp ihq =>
    simp [Stmt.toProg, ifThen, resolvePar, ihp, ihq, bind, Except.bind, pure, Except.pure]
  | loop c p ih => simp [Stmt.toProg, Lang.loop, resolvePar, ih, bind, Except.bind, pure, Except.pure]
  | scope x e p ih => simp [Stmt.toProg, declare, resolvePar, ih, bind, Except.bind, pure, Except.pure]
  | choice p q ihp ihq => simp [Stmt.toProg, resolvePar, ihp, ihq, bind, Except.bind, pure, Except.pure]
  | prob a b p q ihp ihq => simp [Stmt.toProg, probIf, resolvePar, ihp, ihq, bind, Except.bind]
  | _ => rfl

theorem resolveProcesses_toProg (free : List ℕ) (w : ℕ → List ℕ) (names : List String) (s : Stmt) :
    resolveProcesses free w names s.toProg = .ok s.toProg := by
  have h : resolveProcesses free w names s.toProg = resolvePar {} w names s.toProg := by
    cases s <;> rfl
  rw [h, resolvePar_toProg]

theorem mapM_forall₂ {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → List.Forall₂ (fun a b => f a = .ok b) l l'
  | [], l', h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases ha : f a with
    | error => simp [ha] at h
    | ok b =>
      cases hl : l.mapM f with
      | error => simp [ha, hl] at h
      | ok bs => simp [ha, hl] at h; subst h; exact .cons ha (mapM_forall₂ hl)

theorem one_mapM {bodies : List (ℕ × PB)} {defs : List (ℕ × Stmt)} {msg : ℕ × PB → String → String}
    (h : bodies.mapM (fun x : ℕ × PB => match x.2.one with
      | .ok s => (.ok (x.1, s) : Except String (ℕ × Stmt))
      | .error e => throw (msg x e)) = .ok defs) :
    ∀ k b, (k, b) ∈ defs → ∃ pb, (k, pb) ∈ bodies ∧ pb.one = .ok b := by
  intro k b hb
  induction bodies generalizing defs with
  | nil => simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp at hb
  | cons x bodies ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i y hy
      split at h
      · cases h
      · rename_i ys hys
        simp only [Except.ok.injEq] at h; subst h
        split at hy
        · rename_i s hs
          simp only [Except.ok.injEq] at hy; subst hy
          rcases List.mem_cons.mp hb with e | hb
          · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
            exact ⟨x.2, by simp, hs⟩
          · obtain ⟨pb, hpb, hone⟩ := ih hys hb
            exact ⟨pb, List.mem_cons_of_mem _ hpb, hone⟩
        · cases hy

theorem resolve_mapM {look : ℕ → List ℕ} {names : List String} {l : List (ℕ × P)} {l' : List (ℕ × P)}
    (h : l.mapM (fun x : ℕ × P => (do .ok (x.1, ← resolvePar {} look names x.2) : Except String (ℕ × P)))
      = .ok l') :
    ∀ k p, (k, p) ∈ l → ∃ q, (k, q) ∈ l' ∧ resolvePar {} look names p = .ok q := by
  intro k p hp
  induction l generalizing l' with
  | nil => simp at hp
  | cons x l ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i y hy
      split at h
      · cases h
      · rename_i ys hys
        simp only [Except.ok.injEq] at h; subst h
        split at hy
        · cases hy
        · rename_i q hq
          simp only [Except.ok.injEq] at hy; subst hy
          rcases List.mem_cons.mp hp with e | hp
          · subst e; exact ⟨q, by simp, hq⟩
          · obtain ⟨q', hq', hr⟩ := ih hys hp
            exact ⟨q', List.mem_cons_of_mem _ hq', hr⟩

theorem resolveProgram_free_ok {prog prog' : Program} {free : Option (List ℕ)}
    (h : resolveProgram prog {} free = .ok prog') :
    ∃ look, (match free with
        | some free => resolveProcesses free look prog.names prog.main
        | none => resolvePar {} look prog.names prog.main) = .ok prog'.main ∧
      ∀ k p, (k, p) ∈ prog.defs → ∃ q, (k, q) ∈ prog'.defs ∧ resolvePar {} look prog.names p = .ok q := by
  cases free
  all_goals
    unfold resolveProgram at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i m hm
      split at h
      · cases h
      · rename_i ds hds
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨_, hm, resolve_mapM hds⟩

theorem resolveProgram_ok {prog prog' : Program} (h : resolveProgram prog = .ok prog') :
    ∃ look, resolvePar {} look prog.names prog.main = .ok prog'.main ∧
      ∀ k p, (k, p) ∈ prog.defs → ∃ q, (k, q) ∈ prog'.defs ∧ resolvePar {} look prog.names p = .ok q :=
  resolveProgram_free_ok h

theorem defs_sound {bodies : List (ℕ × PB)} {defs : List (ℕ × Stmt)} {msg : ℕ × PB → String → String}
    {m : P} {names : List String} {procs : List String} {prog : Program} {free : Option (List ℕ)}
    (hd : bodies.mapM (fun x : ℕ × PB => match x.2.one with
      | .ok s => (.ok (x.1, s) : Except String (ℕ × Stmt))
      | .error e => throw (msg x e)) = .ok defs)
    (hr : resolveProgram ⟨m, bodies.map (fun x => (x.1, x.2.p)), names, procs⟩ {} free = .ok prog) :
    ∀ k b, (k, b) ∈ defs → b.commFree = true → (k, b.toProg) ∈ prog.defs := by
  intro k b hb hc
  obtain ⟨pb, hpb, hone⟩ := one_mapM hd k b hb
  obtain ⟨_, -, hld⟩ := resolveProgram_free_ok hr
  obtain ⟨q, hq, hres⟩ := hld k pb.p (List.mem_map.mpr ⟨(k, pb), hpb, rfl⟩)
  rw [← PB.one_sound hone hc, resolvePar_toProg] at hres
  cases hres; exact hq

/-- **The parser's two readings agree.** When a token list reads both as a
program (`parseToksMode`, with b4's numbers) and, for the b4 compiler, as statements
(`parseToksShadow`), a lone statement without communication means the program's
main part, and each named statement without communication means its
definition. -/
theorem shadow_sound {names : List String} {ts : Toks} {sh : Shadow} {prog : Program}
    (hs : parseToksShadow names ts = .ok sh) (hm : parseToksMode true names ts true = .ok prog) :
    (∀ st, sh.procs = [st] → st.commFree = true → prog.main = st.toProg) ∧
      ∀ k b, (k, b) ∈ sh.defs → b.commFree = true → (k, b.toProg) ∈ prog.defs := by
  unfold parseToksShadow at hs
  unfold parseToksMode at hm
  cases hraw : parseToksRaw true names ts (float := true) with
  | error e => simp [hraw, bind, Except.bind] at hs
  | ok r =>
    obtain ⟨main, st⟩ := r
    rw [hraw] at hs hm
    simp only [bind, Except.bind] at hs
    cases main with
    | some p =>
      simp only at hs hm
      split at hs
      · cases hs
      · rename_i procs hprocs
        split at hs
        · cases hs
        · rename_i defs hdefs
          simp only [Except.ok.injEq] at hs; subst hs
          refine ⟨fun s hs₁ hc => ?_, defs_sound hdefs hm⟩
          obtain ⟨_, hlm, -⟩ := resolveProgram_free_ok hm
          simp only at hs₁ hlm; subst hs₁
          rw [(p.sound _ hprocs).2 s rfl hc |>.symm, resolveProcesses_toProg] at hlm
          simp only [Except.ok.injEq] at hlm; exact hlm.symm
    | none =>
      simp only at hs hm
      split at hs
      · simp [throw, throwThe, MonadExceptOf.throw] at hs
      · split at hs
        · cases hs
        · rename_i defs hdefs
          simp only [Except.ok.injEq] at hs; subst hs
          split at hm
          · cases hm
          · refine ⟨fun s hs₁ hc => ?_, defs_sound hdefs hm⟩
            obtain ⟨_, hlm, -⟩ := resolveProgram_free_ok hm
            simp only [List.cons.injEq, and_true] at hs₁; subst hs₁
            have hlm : (Except.ok (.call 0) : Except String P) = .ok prog.main := hlm
            simp only [Except.ok.injEq] at hlm; exact hlm.symm

/-- Parse a whole token list, starting from a table of variable names already in
use; it is a network when it has channels and a `||`. -/
def parseToksWith (names : List String) (ts : Toks) (float : Bool := false) :
    Except String Program :=
  parseToksMode false names ts float

/-- What `takeItems` does to a list: item `j` comes from `b` when it is listed and
is in the list, and stays as it was when it is not. -/
theorem getElem?_takeItems (b : Value) (is : List ℕ) (as : List Value) :
    ∃ as' : List Value, takeItems (.list as) b (.list (is.map fun i => .list [.int i])) = .list as' ∧
      as'.length = as.length ∧
      ∀ j : ℕ, j < as.length → as'[j]? = if j ∈ is then some (b.index j) else as[j]? := by
  induction is generalizing as with
  | nil => exact ⟨as, rfl, rfl, by simp⟩
  | cons i is ih =>
    by_cases hi : i < as.length
    · obtain ⟨as', h, hl, hj⟩ := ih (as.set i (b.index i))
      refine ⟨as', ?_, by simpa using hl, fun j hlt => ?_⟩
      · rw [← h]
        simp [takeItems, itemAt, Value.update, hi]
      · rw [hj j (by simpa using hlt)]
        by_cases hm : j ∈ is
        · simp [hm]
        · by_cases hij : i = j
          · subst hij; simp [hm, hi]
          · simp [hm, Ne.symm hij, List.getElem?_set_ne hij]
    · obtain ⟨as', h, hl, hj⟩ := ih as
      refine ⟨as', ?_, hl, fun j hlt => ?_⟩
      · rw [← h]
        simp [takeItems, itemAt, Value.update, hi]
      · rw [hj j hlt]
        have : j ≠ i := by omega
        simp [this]

/-- The channels `parseToksWith` makes of a token list, each with its variable and
its cursor variable. -/
def chansOf (names : List String) (ts : Toks) : List (String × ℕ × ℕ) :=
  let defs := scanDefs (ts.length + 1) ts []
  let (names, _) := internParams defs names
  (internChans (scanChans ts []) names).2

/-- The open actions of a program that is not a network. Reading it again for a shared
array (`parseSharing`) keeps the variables they are written with. -/
def actionsOf (names : List String) (ts : Toks) : Except String (List Action) := do
  .ok (← parseToksRaw false names ts).2.actions

/-- For each array, a hidden variable that lists the items a process assigned. -/
def itemNames : List ℕ → List String → List String × List (ℕ × ℕ)
  | [], names => (names, [])
  | x :: xs, names =>
    let (m, names) := intern ("#" ++ names.getD x "?" ++ ".items") names
    let (names, rest) := itemNames xs names
    (names, (x, m) :: rest)

/-- Read a token list to run it as a network: the program, and the arrays that two
of its processes both assign, each with the hidden variable that lists the items a
process assigned. When there are such arrays the list is read again to keep those
lists, as `parseSharing` does; the names found by the first reading keep their
variables. Each process has its own array and its own list, so what the array is
in the end, and whether two processes assigned one item, is read off after the
run (`NetProgram.value`, `NetProgram.clash`). With
`float`, numbers are b4's. -/
def parseNetwork (net : Bool) (names : List String) (ts : Toks) (float : Bool := false) :
    Except String (Program × List (ℕ × ℕ)) := do
  if !(net || isNet (chansOf names ts) ts) then return (← parseToksMode false names ts float, [])
  let prog ← parseToksMode true names ts float
  let w := procWrites prog.defs (prog.defs.length * (prog.names.length + 1) + 1) []
  match (processOverlaps (fun k => (w.lookup k).getD []) prog.main).eraseDups with
  | [] => .ok (prog, [])
  | xs =>
    let (names, items) := itemNames xs prog.names
    let (main, st) ← parseToksRaw true names ts items float
    let prog ← resolveProgram (← fileProgram main st) {} (some (st.indexed ++ items.map (·.2)))
    .ok (prog, items)

/-- Parse a whole token list with no names in use. -/
def parseToks (ts : Toks) : Except String Program := parseToksWith [] ts

/-! ### Specifications as statements

A specification is an expression, and nothing marks where it starts or ends. So it
is found before the parser runs, from what may stand around it, and becomes one
token. The parser then treats it as it treats a name, and so do the b4 compiler and
the networks. A line break counts here, as nowhere else in the language: it ends a
specification, unless the line ends or the next one begins with an operator. -/

/-- Whether a word is a final value, `z'`. -/
def isPrimed (w : String) : Bool := w.endsWith "'"

/-- A final value is an error outside a specification. -/
def noPrime : Tok → Except String Unit
  | .word w => if isPrimed w then
      .error s!"'{w.dropEnd 1}′' is a final value, which only a specification may use \
        (begin a specification on a line of its own, or after '.' or '⇐')"
    else .ok ()
  | _ => .ok ()

/-- The operators that make a binary. -/
private def isTestOp : Tok → Bool
  | .sym s => ["=", "!=", "<", "<=", ">", ">=", "/\\", "\\/", "=>", "<-", "==", "-->", "<--", "¬"].contains s
  | .word w => w == "and" || w == "not"
  | _ => false

/-- The tokens that have an operand on their left, so no line begins with one anew. -/
private def joinsLeft : Tok → Bool
  | .sym s => !["(", "[", "¬", "#", "√"].contains s
  | .word w => ["and", "div", "mod"].contains w
  | _ => false

/-- The tokens that have an operand on their right, so no line ends after one. -/
private def joinsRight : Tok → Bool
  | .sym s => ![")", "]", ".", "?", "||", "<=="].contains s
  | .word w => ["and", "not", "div", "mod", "ensure", "assert", "if", "while", "when", "rand", "log", "floor"].contains w
  | _ => false

/-- The tokens after which a statement begins. A `)` or a `fi` is one only when it
closes a program; those of an expression are read with it. -/
private def beforeStmt : Tok → Bool
  | .sym s => [".", "||", "<==", ")"].contains s
  | .word w => ["or", "then", "else", "do", "in", "fi", "od", "end", "ok", "tick"].contains w
  | .spec _ => true
  | _ => false

/-- The tokens that no specification has outside brackets. -/
private def endsSpec : Tok → Bool
  | .sym s => [".", "||", "<==", ":=", "!", "?", ",", ";", ";..", ")", "]"].contains s
  | .word w => w != "if" && isKeyword w && !["and", "not", "div", "mod", "true", "false", "log", "floor"].contains w
  | .spec _ => true
  | _ => false

private def opens (t : Tok) : Bool := t == .sym "(" || t == .sym "[" || t == .word "if"

private def closes (t : Tok) : Bool := t == .sym ")" || t == .sym "]" || t == .word "fi"

/-- A token, and whether a new line begins at it. -/
abbrev LTok := Bool × Tok

/-- Split off the tokens up to the end of the bracket (or `if`) they are in, `d + 1` deep. -/
private def takeGroup : ℕ → List LTok → List LTok × List LTok
  | _, [] => ([], [])
  | d, t :: ts =>
    if closes t.2 then
      match d with
      | 0 => ([t], ts)
      | d + 1 => let (g, rest) := takeGroup d ts; (t :: g, rest)
    else let (g, rest) := takeGroup (if opens t.2 then d + 1 else d) ts; (t :: g, rest)

/-- Split off the tokens that can be one specification, `d` brackets deep. `first`
says that none is taken yet, so a new line does not end it. -/
private def takeSpec : ℕ → Bool → List LTok → List LTok × List LTok
  | _, _, [] => ([], [])
  | d, first, t :: ts =>
    if d == 0 && (endsSpec t.2 || (t.1 && !first)) then ([], t :: ts)
    else
      let d := if opens t.2 then d + 1 else if closes t.2 then d - 1 else d
      let (g, rest) := takeSpec d false ts
      (t :: g, rest)

/-- Which of `even` and `odd` are operators in a program, before its specifications are
read: as `parityOps` has it, but from what the text itself defines. In `even y ⇐ ok`
the word is an operator, and in `even(y) ⇐ ok` it is the name of a specification. -/
private def rawParity (ts : Toks) : List String :=
  let defs := (scanDefs (ts.length + 1) ts []).map (·.1)
  ["even", "odd"].filter fun w => !defs.contains w && !usedAsName [] w ts

/-- Whether an operator that makes a binary is outside every bracket. `parity` says
which of `even` and `odd` are operators. -/
private def hasTestOp (parity : List String) : ℕ → List LTok → Bool
  | _, [] => false
  | d, t :: ts => (d == 0 && (isTestOp t.2 || match t.2 with
      | .word w => parity.contains w
      | _ => false)) ||
    hasTestOp parity (if opens t.2 then d + 1 else if closes t.2 then d - 1 else d) ts

/-- Without the parentheses around the whole. -/
private def stripParens : ℕ → List LTok → List LTok
  | f + 1, (b, .sym "(") :: ts =>
    match takeGroup 0 ts with
    | (g, []) => stripParens f g.dropLast
    | _ => (b, .sym "(") :: ts
  | _, ts => ts

/-- Whether an expression can be a binary, so that it can be a specification. -/
def Exp.mayTest : Exp → Bool
  | .lit v => (v matches .bool _)
  | .var _ | .index _ _ => true
  | .un op _ => (op matches .not)
  | .bin op _ _ => (op matches .eq | .ne | .lt | .le | .gt | .ge | .and | .or | .imp)
  | .cond _ a b => a.mayTest && b.mayTest
  | _ => false

/-- A specification's tokens without the parentheses around the whole, and its text. -/
private def specText (ts : List LTok) : Toks × String :=
  let ts := (stripParens ts.length ts).map (·.2)
  -- the prime as the book has it, which is easier to read inside quotes, and the
  -- constants too, so that `⊤` alone is not the keyword `true`
  (ts, " ".intercalate (ts.map fun
    | .word "true" => "⊤"
    | .word "false" => "⊥"
    | .word w => if isPrimed w then (w.dropEnd 1).toString ++ "′" else w
    | t => t.render))

/-- A specification's tokens as its one token, after a check that they are one. `modulus`
is that of `⊕`. -/
private def specTok (modulus : Option ℕ) (ts : List LTok) : Except String Tok := do
  let (ts, text) := specText ts
  let bad := fun (why : String) => s!"in the specification '{text}': {why}"
  if let some (.word w) := ts.find? fun | .word w => isPrimed w && isKeyword (w.dropEnd 1).toString | _ => false then
    throw (bad s!"'{(w.dropEnd 1).toString}' is a keyword")
  let (e, st) ← (parseExp (8 * ts.length + 32) (PS.forExp ts [] (parityOps [] [] ts) (modulus := modulus))).mapError bad
  match st.toks with
  | t :: _ => throw (bad s!"unexpected '{t.render}'")
  | [] => if e.mayTest then .ok (.spec text) else throw (bad "its value is not a binary")

/-- Whether a condition, `d` brackets deep and up to its `then`, has a final value. -/
private def condPrimed : ℕ → List LTok → Bool
  | _, [] => false
  | 0, (_, .word "then") :: _ => false
  | d, (_, t) :: ts => (match t with | .word w => isPrimed w | _ => false) ||
    condPrimed (if opens t then d + 1 else if closes t then d - 1 else d) ts

/-- The `if` that begins here, when it is a specification and not a program: its
condition has a final value, or it is refined as a whole somewhere (`heads`). -/
private def ifSpec (heads : List String) : List LTok → Option (List LTok × List LTok)
  | (b, .word "if") :: ts =>
    let (g, rest) := takeGroup 0 ts
    let g := (b, .word "if") :: g
    if (condPrimed 0 ts && !g.any (·.2 == .sym ":=")) || (!heads.isEmpty && heads.contains (specText g).2)
    then some (g, rest) else none
  | _ => none

/-- The specification that begins here, if one does, and what follows it. `stmt`
says that a statement must begin here; if not, one may, at a new line, and it takes
a final value or a `⇐` after it to show that one does. -/
private def specHere (parity heads : List String) (stmt : Bool) (ts : List LTok) : Option (List LTok × List LTok) :=
  let (g, rest) := takeSpec 0 true ts
  let next := rest.head?.map (·.2)
  let refined := next == some (.sym "<==")
  let primed := g.any fun | (_, .word w) => isPrimed w | _ => false
  -- `(` and `if` begin a program, unless an operator follows what they enclose
  let program : Bool := match ts with
    | (_, t) :: ts => opens t && t != .sym "[" &&
      match (takeGroup 0 ts).2 with
      | (new, t) :: _ => t != .sym "<==" && (new || !joinsLeft t || endsSpec t)
      | [] => true
    | [] => true
  let assigned := match next with
    | some (.sym s) => [":=", ",", "!", "?"].contains s
    | _ => false
  -- the parentheses around the whole do not count, and a refined `if` is no program
  let bare := stripParens g.length g
  let test := hasTestOp parity 0 bare || (refined && (bare.head?.map (·.2)) == some (.word "if")) ||
    match bare with
    | [(_, .word w)] => w == "true" || w == "false"
    | _ => false
  if program then ifSpec heads ts else
  if assigned || !(primed || test) || !(stmt || primed || refined) then none
  else some (g, rest)

/-- Make each specification that is a statement, or is refined, one token. `prev` is
the token before, and `stmt` says that a statement begins here. -/
private def readSpecs (modulus : Option ℕ) (parity heads : List String) : ℕ → Bool → Option Tok → List LTok → Except String Toks
  | _, _, _, [] => .ok []
  | 0, _, _, _ => .error "program too long"
  | f + 1, stmt, prev, (new, t) :: ts =>
    -- an `if` where no operand is wanted begins a statement
    let stmt := stmt || (t == .word "if" && !(prev.map joinsRight).getD false)
    match if stmt || new then specHere parity heads stmt ((new, t) :: ts) else none with
    | some (g, rest) => do
      let s ← specTok modulus g
      .ok (s :: (← readSpecs modulus parity heads f true (some s) rest))
    | none =>
      if !stmt && opens t then do
        -- a part of an expression
        let (g, rest) := takeGroup 0 ts
        let g := t :: g.map (·.2)
        g.forM noPrime
        .ok (g ++ (← readSpecs modulus parity heads f false g.getLast? rest))
      else do
        noPrime t
        let mark := if t == .word "open" && prev == some (.sym "<==") &&
          (ts.head?.map (·.1)).getD false then [openMark] else []
        .ok (t :: mark ++ (← readSpecs modulus parity heads f ((stmt && t == .sym "(") || beforeStmt t) (some t) ts))

/-- Tokenize each line, and mark the tokens at which a new line begins. A line that
goes on with the expression of the line before is not a new one. -/
private def lineToks (prev : Option Tok) : List (List Char) → Except String (List LTok)
  | [] => .ok []
  | cs :: lines => do
    match ← tokenize (cs.length + 1) cs with
    | [] => lineToks prev lines
    | t :: ts =>
      let new := !joinsLeft t && !(prev.map joinsRight).getD false
      .ok ((new, t) :: ts.map (false, ·) ++ (← lineToks (t :: ts).getLast? lines))

/-- The lines of a text. -/
private def splitLines : List Char → List (List Char)
  | [] => [[]]
  | '\n' :: cs => [] :: splitLines cs
  | c :: cs => match splitLines cs with
    | l :: ls => (c :: l) :: ls
    | [] => [[c]]

/-- The specifications that are refined, of those that are an `if`. -/
private def ifHeads : Toks → List String
  | .spec w :: ts => (if (ts.head? == some (.sym "<==")) && w.startsWith "if " then [w] else []) ++ ifHeads ts
  | _ :: ts => ifHeads ts
  | [] => []

/-- The tokens of a program's text, each specification one token: what the parser
is given. -/
def readToks (src : String) : Except String Toks := do
  let ts ← lineToks none (splitLines src.toList)
  -- the program begins after the declaration of `⊕`; a wrong one is for the parser to report
  let raw := ts.map (·.2)
  let (modulus, after) := (parseModulus raw).toOption.getD (none, raw)
  let k := ts.length - after.length
  let read : List String → Except String Toks := fun heads => do
    .ok (raw.take k ++ (← readSpecs modulus (rawParity raw) heads (ts.length + 1) true none (ts.drop k)))
  let first ← read []
  -- an `if` that is refined as a whole is a specification where it is called too
  match ifHeads first with
  | [] => .ok first
  | heads => read heads

/-- Parse a lone expression, given the variable names in use. -/
def parseExpression (names : List String) (src : String) (float : Bool := false) :
    Except String (Exp × List String) := do
  let ts ← tokenize (src.length + 1) src.toList
  ts.forM noPrime
  match parseExp (8 * ts.length + 32) (PS.forExp ts names (parityOps names [] ts) float) with
  | .ok (e, st) =>
    match st.toks with
    | [] => .ok (e, st.names)
    | t :: _ => .error s!"unexpected '{t.render}' after the end of the expression"
  | .error e => .error e

/-- Parse a program, given the variable names already in use. -/
def parseProgramWith (names : List String) (src : String) : Except String Program := do
  parseToksWith names (← readToks src)

/-- Parse a program. -/
def parseProgram (src : String) : Except String Program := parseProgramWith [] src

/-! ### States -/

/-- A state, written out: each name in the table with its value. The loops'
hidden variables are not shown. -/
def renderState (names : List String) (s : St) : String :=
  ", ".intercalate ((names.zipIdx.filter fun (w, _) => !w.startsWith "#").map
    fun (w, k) => s!"{w} = {(s k).render}")

/-- An item of a variable, as a program writes it: `A 1`. -/
def itemName (names : List String) (x : ℕ) (item : Value) : String :=
  " ".intercalate (names.getD x "?" :: item.toList.map Value.render)

/-- The item that two processes both assigned, in a state that a program read by
`parseSharing true` reaches. -/
def clashIn (names : List String) (s : St) : Option String := do
  match (s (← names.idxOf? "#clash")).toList with
  | [.int x, i] => some (itemName names x.toNat i)
  | _ => none

/-! ### Demonstrations, from their tokens

Each demonstration is stated of its token list: the kernel parses the tokens and
runs the program it gets, so these are facts about what the parser produces,
not about a program written separately in Lean. That the tokenizer takes each
source to those tokens is checked by `interp --selftest`, since reducing a string
to its characters in the kernel is prohibitively slow. The facts are checked by
`decide` evaluated in the kernel, which reduces the parser far faster than the
elaborator does. -/

namespace Demo

/-- `i:= 0. s:= 0. while i ≠ n do i:= i+1. s:= s+i od`, with `n` given on the
command line. -/
def sumToSrc : String := "i:= 0. s:= 0. while i ≠ n do i:= i+1. s:= s+i od"

/-- Its tokens. -/
def sumToToks : Toks :=
  [.word "i", .sym ":=", .num 0, .sym ".",
   .word "s", .sym ":=", .num 0, .sym ".",
   .word "while", .word "i", .sym "!=", .word "n", .word "do",
     .word "i", .sym ":=", .word "i", .sym "+", .num 1, .sym ".",
     .word "s", .sym ":=", .word "s", .sym "+", .word "i",
   .word "od"]

/-- The names given on the command line come first in the table, the others in
order of appearance, and a program with no refinements defines nothing. -/
theorem parse_sumTo :
    (parseToksWith ["n"] sumToToks).map (fun prog => (prog.names, prog.procs, prog.defs.length)) =
      .ok (["n", "i", "s"], [], 0) := by decide +kernel

/-- `1 + ... + 10 = 55`, computed by the interpreter from the parsed tokens and
checked by the kernel. -/
theorem sumTo_ten :
    ((parseToksWith ["n"] sumToToks).toOption.bind fun prog =>
      prog.run 100 (initWith [(0, .int 10)])).map (· 2) = some (.int 55) := by decide +kernel

/-- `s:= 0 or s:= 1. ensure s = 1`, the example of Section 5.4.0. -/
def backtrackSrc : String := "s:= 0 or s:= 1. ensure s = 1"

def backtrackToks : Toks :=
  [.word "s", .sym ":=", .num 0, .word "or", .word "s", .sym ":=", .num 1, .sym ".",
   .word "ensure", .word "s", .sym "=", .num 1]

theorem parse_backtrack :
    (parseToks backtrackToks).map (fun prog => (prog.names, prog.procs)) = .ok (["s"], []) := by
  decide +kernel

/-- The search finds the one poststate; the deterministic run finds none. -/
theorem backtrack_runAll :
    ((parseToks backtrackToks).toOption.map fun prog => (prog.runAll 10 init).map (· 0)) =
      some [.int 1] := by decide +kernel

theorem backtrack_run :
    ((parseToks backtrackToks).toOption.map fun prog => (prog.run 10 init).isSome) =
      some false := by decide +kernel

/-- The two examples of Section 5.1.0, as source text. -/
def arraysSrc : String := "A:= [0;0;0;0;0]. A 2:= 3. i:= 2. A i:= 4. b:= A i = A 2"

def arraysToks : Toks :=
  [.word "A", .sym ":=", .sym "[", .num 0, .sym ";", .num 0, .sym ";", .num 0, .sym ";",
     .num 0, .sym ";", .num 0, .sym "]", .sym ".",
   .word "A", .num 2, .sym ":=", .num 3, .sym ".",
   .word "i", .sym ":=", .num 2, .sym ".",
   .word "A", .word "i", .sym ":=", .num 4, .sym ".",
   .word "b", .sym ":=", .word "A", .word "i", .sym "=", .word "A", .num 2]

/-- The large operators bind loosest: `b:= ⊤ ∧ ⊥ == ⊥ ∧ ⊤` is `b:= (⊤ ∧ ⊥) = (⊥ ∧ ⊤)`,
which is `⊤`, whereas the small `=` would bind first. And `⊥ <-- ⊤` is `⊤ ⇒ ⊥`. -/
theorem big_ops :
    ((tokenize 100 "b:= true /\\ false == false /\\ true. c:= false <-- true. d:= true -> false --> false".toList).toOption.bind
      fun ts => (parseToks ts).toOption.bind fun prog => prog.run 10 init).map
        (fun s => (s 0, s 1, s 2)) = some (.bool true, .bool false, .bool true) := by
  decide +kernel

/-- `<-` right before a digit is `<` then `-`: `x<-1` is `x < -1`, while `x <- 1`
is `x ⇐ 1`. -/
theorem lt_neg_tokens :
    tokenize 10 "x<-1".toList = .ok [.word "x", .sym "<", .sym "-", .num 1] ∧
    tokenize 10 "x <- 1".toList = .ok [.word "x", .sym "<-", .num 1] := by
  decide +kernel

/-- `A 2:= 3. i:= 2. A i:= 4. A i = A 2` "should equal ⊤", and does. -/
theorem arrays_run :
    ((parseToks arraysToks).toOption.bind fun prog => prog.run 20 init).map (· 2) =
      some (.bool true) := by decide +kernel

/-! #### Named specifications: the list summation of Section 4.1.1

The book's development, as refinements: `A ⇐ s:= 0. n:= 0. B` and
`B ⇐ if n = #L then ok else s:= s + L n. n:= n+1. B fi`, where `B` on the right
is a recursive call. -/

def listSumSrc : String := "A ⇐ s:= 0. n:= 0. B\nB ⇐ if n = #L then ok else s:= s + L n. n:= n+1. B fi"

def listSumToks : Toks :=
  [.word "A", .sym "<==", .word "s", .sym ":=", .num 0, .sym ".", .word "n", .sym ":=",
   .num 0, .sym ".", .word "B", .word "B", .sym "<==", .word "if", .word "n", .sym "=",
   .sym "#", .word "L", .word "then", .word "ok", .word "else", .word "s", .sym ":=",
   .word "s", .sym "+", .word "L", .word "n", .sym ".", .word "n", .sym ":=", .word "n",
   .sym "+", .num 1, .sym ".", .word "B", .word "fi"]

/-- The sum of `[3; 1; 4; 1; 5]` is `14`, computed by the interpreter from the
refinements and checked by the kernel. -/
theorem listSum_run :
    ((parseToksWith ["L"] listSumToks).toOption.bind fun prog =>
      prog.run 50 (initWith [(0, .list [.int 3, .int 1, .int 4, .int 1, .int 5])])).map (· 1) =
      some (.int 14) := by decide +kernel

/-! #### The exit-loop of Section 5.2.1 -/

/-- `do exit when n ≤ x. x:= x+1 od`, which counts `x` up to `n`: the book's
`x′ = max x n` (`ExitLoopExample.count_up`). -/
def exitLoopSrc : String := "do exit when n ≤ x. x:= x+1 od"

def exitLoopToks : Toks :=
  [.word "do", .word "exit", .word "when", .word "n", .sym "<=", .word "x", .sym ".",
   .word "x", .sym ":=", .word "x", .sym "+", .num 1, .word "od"]

/-- The loop is compiled to a fresh specification refined by the loop body, and
the main program is a call of it. -/
theorem parse_exitLoop :
    (parseToksWith ["n"] exitLoopToks).map (fun prog => (prog.procs, prog.defs.map (·.1))) =
      .ok (["do#0"], [0]) := by decide +kernel

theorem exitLoop_run :
    ((parseToksWith ["n"] exitLoopToks).toOption.bind fun prog =>
      prog.run 50 (initWith [(0, .int 5)])).map (· 1) = some (.int 5) := by decide +kernel

theorem exitLoop_run_above :
    ((parseToksWith ["n", "x"] exitLoopToks).toOption.bind fun prog =>
      prog.run 50 (initWith [(0, .int 5), (1, .int 9)])).map (· 1) = some (.int 9) := by
  decide +kernel

/-! #### A deep exit -/

/-- Two loops, the inner one leaving both with `exit 2`. -/
def deepExitSrc : String := "i:= 0. s:= 0. do j:= 0. do exit 2 when i × j > 6. exit when j = 3. j:= j+1. s:= s+1 od. i:= i+1 od"

def deepExitToks : Toks :=
  [.word "i", .sym ":=", .num 0, .sym ".", .word "s", .sym ":=", .num 0, .sym ".",
   .word "do", .word "j", .sym ":=", .num 0, .sym ".", .word "do", .word "exit", .num 2,
   .word "when", .word "i", .sym "*", .word "j", .sym ">", .num 6, .sym ".", .word "exit",
   .word "when", .word "j", .sym "=", .num 3, .sym ".", .word "j", .sym ":=", .word "j",
   .sym "+", .num 1, .sym ".", .word "s", .sym ":=", .word "s", .sym "+", .num 1,
   .word "od", .sym ".", .word "i", .sym ":=", .word "i", .sym "+", .num 1, .word "od"]

/-- It stops the first time `i × j > 6`, at `i = 3`, `j = 3`, having counted
`12` inner iterations. -/
theorem deepExit_run :
    ((parseToks deepExitToks).toOption.bind fun prog => prog.run 200 init).map
      (fun s => (s 0, s 1, s 2)) = some (.int 3, .int 12, .int 3) := by decide +kernel

/-! #### The for-loop of Section 5.2.3 -/

/-- `for i:= 1;..n+1 do s:= s + i od`, summing `1` to `n`. -/
def forLoopSrc : String := "s:= 0. for i:= 1;..n+1 do s:= s + i od"

def forLoopToks : Toks :=
  [.word "s", .sym ":=", .num 0, .sym ".", .word "for", .word "i", .sym ":=", .num 1,
   .sym ";..", .word "n", .sym "+", .num 1, .word "do", .word "s", .sym ":=", .word "s",
   .sym "+", .word "i", .word "od"]

theorem forLoop_run :
    ((parseToksWith ["n"] forLoopToks).toOption.bind fun prog =>
      prog.run 100 (initWith [(0, .int 10)])).map (· 1) = some (.int 55) := by decide +kernel

/-! #### A procedure with parameters, Section 5.5.2 -/

/-- Euclid's algorithm as a recursive procedure: a call `Gcd(a, b)` is the book's
`new a := ...· new b := ...· body`, the arguments computed first. -/
def gcdSrc : String := "Gcd(a, b) ⇐ if b = 0 then g:= a else Gcd(b, a mod b) fi\nGcd(x, y)"

def gcdToks : Toks :=
  [.word "Gcd", .sym "(", .word "a", .sym ",", .word "b", .sym ")", .sym "<==", .word "if",
   .word "b", .sym "=", .num 0, .word "then", .word "g", .sym ":=", .word "a",
   .word "else", .word "Gcd", .sym "(", .word "b", .sym ",", .word "a", .word "mod",
   .word "b", .sym ")", .word "fi", .word "Gcd", .sym "(", .word "x", .sym ",", .word "y",
   .sym ")"]

/-! #### Specifications as names -/

/-- The slow exponentiation of the fast exponentiation lecture, each specification
standing for itself: the second refinement is the one of its slides. -/
def specsSrc : String :=
  "z′ = x^y ⇐ z:= 1. z′ = z×x^y\n\
  z' = z*x^y <== if y=0 then ok else y>0 => z'=z*x^y fi\n\
  y>0 ⇒ z′ = z×x^y ⇐ z:= z×x. y:= y-1. z′ = z×x^y"

/-- Its tokens: a specification is one, however it is spelled. -/
def specsToks : Toks :=
  [.spec "z′ = x ^ y", .sym "<==", .word "z", .sym ":=", .num 1, .sym ".", .spec "z′ = z * x ^ y",
   .spec "z′ = z * x ^ y", .sym "<==", .word "if", .word "y", .sym "=", .num 0, .word "then",
     .word "ok", .word "else", .spec "y > 0 => z′ = z * x ^ y", .word "fi",
   .spec "y > 0 => z′ = z * x ^ y", .sym "<==", .word "z", .sym ":=", .word "z", .sym "*",
     .word "x", .sym ".", .word "y", .sym ":=", .word "y", .sym "-", .num 1, .sym ".",
     .spec "z′ = z * x ^ y"]

/-- `3^4 = 81`. -/
theorem specs_run :
    ((parseToksWith ["x", "y", "z"] specsToks).toOption.bind fun prog =>
      prog.run 50 (initWith [(0, .int 3), (1, .int 4)])).map (fun s => (s 0, s 1, s 2)) =
      some (.int 3, .int 0, .int 81) := by decide +kernel

/-- Without its last refinement, the program calls a specification that has none,
and that is what the parser says. A lone name is such a call too. -/
theorem unrefined_calls :
    [specsToks.take 18, [.word "z", .sym ":=", .num 1, .sym ".", .word "P"],
      [.word "P", .sym "(", .num 2, .sym ")", .word "or", .word "ok"]].map
        (fun ts => (parseToks ts).map (·.procs)) =
      [.error (unrefined "y > 0 => z′ = z * x ^ y"), .error (unrefined "P"),
       .error (unrefined "P")] := by decide +kernel

/-- Insertion sort of an array `A` of `n` items, item by item: a program the b4
compiler takes, arrays and all. -/
def sortSrc : String :=
  "i:= 1. while i < n do j:= i. while 0 < j do if A (j-1) > A j then t:= A j. A j:= A (j-1). \
  A (j-1):= t. j:= j-1 else j:= 0 fi od. i:= i+1 od"

def sortToks : Toks :=
  [.word "i", .sym ":=", .num 1, .sym ".", .word "while", .word "i", .sym "<", .word "n",
   .word "do", .word "j", .sym ":=", .word "i", .sym ".", .word "while", .num 0, .sym "<",
   .word "j", .word "do", .word "if", .word "A", .sym "(", .word "j", .sym "-", .num 1, .sym ")",
   .sym ">", .word "A", .word "j", .word "then", .word "t", .sym ":=", .word "A", .word "j",
   .sym ".", .word "A", .word "j", .sym ":=", .word "A", .sym "(", .word "j", .sym "-", .num 1,
   .sym ")", .sym ".", .word "A", .sym "(", .word "j", .sym "-", .num 1, .sym ")", .sym ":=",
   .word "t", .sym ".", .word "j", .sym ":=", .word "j", .sym "-", .num 1, .word "else",
   .word "j", .sym ":=", .num 0, .word "fi", .word "od", .sym ".", .word "i", .sym ":=",
   .word "i", .sym "+", .num 1, .word "od"]

/-- It sorts `[5; 3; 9; 1; 4; 2]`. -/
theorem sort_run :
    ((parseToksWith ["n", "A"] sortToks).toOption.bind fun prog =>
      prog.run 1000 (initWith [(0, .int 6), (1, .list ([5, 3, 9, 1, 4, 2].map .int))])).map (· 1) =
      some (.list ([1, 2, 3, 4, 5, 9].map .int)) := by
  decide +kernel

/-- Subset sum, by backtracking: choose for each item of `A` whether it is in
(`X i = 1`), and `ensure` the chosen ones add up to `t`. -/
def subsetSrc : String :=
  "i:= 0. s:= 0. while i < n do (X i:= 0 or (X i:= 1. s:= s + A i)). i:= i + 1 od. ensure s = t"

def subsetToks : Toks :=
  [.word "i", .sym ":=", .num 0, .sym ".", .word "s", .sym ":=", .num 0, .sym ".",
   .word "while", .word "i", .sym "<", .word "n", .word "do", .sym "(", .word "X", .word "i",
   .sym ":=", .num 0, .word "or", .sym "(", .word "X", .word "i", .sym ":=", .num 1, .sym ".",
   .word "s", .sym ":=", .word "s", .sym "+", .word "A", .word "i", .sym ")", .sym ")", .sym ".",
   .word "i", .sym ":=", .word "i", .sym "+", .num 1, .word "od", .sym ".", .word "ensure",
   .word "s", .sym "=", .word "t"]

/-- `gcd(1071, 462) = 21`. -/
theorem gcd_run :
    ((parseToksWith ["x", "y"] gcdToks).toOption.bind fun prog =>
      prog.run 100 (initWith [(0, .int 1071), (1, .int 462)])).map (· 4) = some (.int 21) := by
  decide +kernel

/-! #### Simultaneous assignment -/

/-- `x, y:= y, x` swaps: both values are computed before either is assigned. -/
def swapSrc : String := "x, y:= y, x"

def swapToks : Toks :=
  [.word "x", .sym ",", .word "y", .sym ":=", .word "y", .sym ",", .word "x"]

theorem swap_run :
    ((parseToksWith ["x", "y"] swapToks).toOption.bind fun prog =>
      prog.run 10 (initWith [(0, .int 1), (1, .int 2)])).map (fun s => (s 0, s 1)) =
      some (.int 2, .int 1) := by decide +kernel

/-! #### Channels, Section 9.1.1 -/

/-- The first example of Section 9.1.1, `c?. d! even c`: read a number from `c`
and write whether it is even to `d`. -/
def evenSrc : String := "c?. d! c mod 2 = 0"

def evenToks : Toks :=
  [.word "c", .sym "?", .sym ".", .word "d", .sym "!", .word "c", .word "mod", .num 2,
   .sym "=", .num 0]

/-- From the script `[4]` on `c`, the script written to `d` is `[⊤]`. -/
theorem even_run :
    ((parseToksWith ["c"] evenToks).toOption.bind fun prog =>
      prog.run 20 (initWith [(0, .list [.int 4])])).map (fun s => s 2) =
      some (.list [.bool true]) := by decide +kernel

/-- With no message on `c`, the input waits: without a clock there is no
poststate, and with one the wait is until `∞`. -/
theorem even_run_empty :
    ((parseToks evenToks).toOption.map fun prog => (prog.run 20 init).isSome) = some false := by
  decide +kernel

theorem even_runT_empty :
    ((parseToks evenToks).toOption.bind fun prog =>
      (prog.runT 20 ⟨init, 0⟩).map (·.t)) = some ⊤ := by decide +kernel

/-! #### `even` and `odd` -/

/-- `even` and `odd` bind as tightly as `¬` and `#`: `odd y-1` would be `(odd y)-1`. -/
def paritySrc : String := "p:= even y. q:= odd y. r:= even (y-1) ∧ y > 0"

def parityToks : Toks :=
  [.word "p", .sym ":=", .word "even", .word "y", .sym ".", .word "q", .sym ":=", .word "odd",
   .word "y", .sym ".", .word "r", .sym ":=", .word "even", .sym "(", .word "y", .sym "-", .num 1,
   .sym ")", .sym "/\\", .word "y", .sym ">", .num 0]

theorem parity_run :
    ([0, 1, 6, -3].map fun y => ((parseToksWith ["y"] parityToks).toOption.bind fun prog =>
      prog.run 10 (initWith [(0, .int y)])).map (fun s => (s 1, s 2, s 3))) =
      [some (.bool true, .bool false, .bool false), some (.bool false, .bool true, .bool true),
       some (.bool true, .bool false, .bool false), some (.bool false, .bool true, .bool false)] := by
  decide +kernel

/-- The operand may also begin with `log`, `floor`, `#` or `if`:
`b:= even floor (log y). c:= odd #[1; 2; 3]. d:= even if b then 1 else 2 fi`. -/
theorem parity_operand :
    ((parseToksWith ["y"] [.word "b", .sym ":=", .word "even", .word "floor", .sym "(", .word "log",
        .word "y", .sym ")", .sym ".", .word "c", .sym ":=", .word "odd", .sym "#", .sym "[", .num 1,
        .sym ";", .num 2, .sym ";", .num 3, .sym "]", .sym ".", .word "d", .sym ":=", .word "even",
        .word "if", .word "b", .word "then", .num 1, .word "else", .num 2, .word "fi"]).toOption.bind
      fun prog => prog.run 10 (initWith [(0, .int 20)])).map (fun s => (s 1, s 2, s 3)) =
      some (.bool true, .bool true, .bool false) := by decide +kernel

/-- A list variable named `even` is still a variable: here `even 1` is its item `1`. -/
theorem parity_variable :
    ((parseToksWith ["even"] [.word "b", .sym ":=", .word "even", .num 1]).toOption.bind fun prog =>
      prog.run 10 (initWith [(0, .list [.int 5, .int 7])])).map (fun s => s 1) =
      some (.int 7) := by decide +kernel

/-- So it is when a later refinement is the first to assign it: `Init. Use` with
`Use ⇐ b:= even 1` before `Init ⇐ even:= [5; 7]`. The other word stays an operator. -/
theorem parity_variable_later :
    ((parseToks [.word "Init", .sym ".", .word "Use", .word "Use", .sym "<==", .word "b", .sym ":=",
        .word "even", .num 1, .sym ".", .word "c", .sym ":=", .word "odd", .num 1,
        .word "Init", .sym "<==", .word "even", .sym ":=", .sym "[", .num 5, .sym ";", .num 7,
        .sym "]"]).toOption.bind fun prog =>
      prog.run 10 init).map (fun s => (s 0, s 2)) = some (.int 7, .bool true) := by decide +kernel

/-- Each way to use the word as a name is seen, wherever it is in the program; the
operator is not taken for one, also before an element assignment to another list. -/
theorem parity_usedAsName :
    ([[.word "x", .sym ",", .word "even", .sym ":=", .num 1, .sym ",", .num 2],
      [.word "new", .word "even", .sym ":=", .num 1, .word "in", .word "ok", .word "end"],
      [.word "for", .word "even", .sym ":=", .num 0, .sym ";..", .num 2, .word "do", .word "ok", .word "od"],
      [.word "P", .sym "(", .word "even", .sym ")", .sym "<==", .word "ok"],
      [.word "even", .sym "(", .word "i", .sym "+", .num 1, .sym ")", .num 0, .sym ":=", .num 1],
      [.word "even", .num 0, .word "if", .word "c", .word "then", .num 0, .word "else", .num 1,
        .word "fi", .sym ":=", .num 1],
      [.word "even", .sym "?"], [.word "even", .sym "!", .num 1],
      [.word "b", .sym ":=", .word "even"],
      [.word "b", .sym ":=", .word "even", .word "y"],
      [.word "b", .sym ":=", .word "even", .sym "(", .word "y", .sym "-", .num 1, .sym ")", .sym ".",
        .word "A", .num 0, .sym ":=", .num 1],
      [.word "if", .word "even", .word "y", .word "then", .word "x", .sym ":=", .num 1, .word "fi"],
      [.word "b", .sym ":=", .word "even", .word "floor", .sym "(", .word "log", .word "y", .sym ")"],
      [.word "b", .sym ":=", .word "even", .word "log", .word "y"],
      [.word "b", .sym ":=", .word "even", .sym "#", .word "A"],
      [.word "b", .sym ":=", .word "even", .word "if", .word "c", .word "then", .num 0, .word "else",
        .num 1, .word "fi"],
      [.word "b", .sym ":=", .word "even", .sym "-", .num 1]
      ] : List Toks).map (usedAsName [] "even") =
      [true, true, true, true, true, true, true, true, true, false, false, false,
        false, false, false, false, true] := by
  decide +kernel

/-- A specification named `even` is still a specification. -/
theorem parity_specification :
    ((parseToks [.word "even", .sym "<==", .word "b", .sym ":=", .num 7]).toOption.bind fun prog =>
      prog.run 10 init).map (fun s => s 0) = some (.int 7) := by decide +kernel

/-- Input until none is waiting, `√c` being the check: the total of the script
on `c` is output on `screen`. -/
def channelSrc : String := "do exit when ¬√c. c?. total:= total + c od. screen! total"

def channelToks : Toks :=
  [.word "do", .word "exit", .word "when", .sym "¬", .sym "√", .word "c", .sym ".",
   .word "c", .sym "?", .sym ".", .word "total", .sym ":=", .word "total", .sym "+",
   .word "c", .word "od", .sym ".", .word "screen", .sym "!", .word "total"]

theorem channel_run :
    ((parseToksWith ["c"] channelToks).toOption.bind fun prog =>
      prog.run 100 (initWith [(0, .list [.int 5, .int 6, .int 7])])).map (fun s => s 2) =
      some (.list [.int 18]) := by decide +kernel

/-! #### Concurrent composition, Section 8.0 -/

/-- `x:= y || y:= x`: each process sees the other's variable at its initial
value, so the two exchange values (`Composition.swap_par`). -/
def parSwapSrc : String := "x:= y || y:= x"

def parSwapToks : Toks :=
  [.word "x", .sym ":=", .word "y", .sym "||", .word "y", .sym ":=", .word "x"]

theorem parSwap_run :
    ((parseToksWith ["x", "y"] parSwapToks).toOption.bind fun prog =>
      prog.run 10 (initWith [(0, .int 1), (1, .int 2)])).map (fun s => (s 0, s 1)) =
      some (.int 2, .int 1) := by decide +kernel

/-- `(x:= x+1. x:= x–1) || y:= x`: "if one process is a sequential composition,
the other cannot see its intermediate values" (`Composition.seq_par`), so `y`
ends with the initial `x`. -/
def seqParSrc : String := "(x:= x+1. x:= x-1) || y:= x"

def seqParToks : Toks :=
  [.sym "(", .word "x", .sym ":=", .word "x", .sym "+", .num 1, .sym ".", .word "x",
   .sym ":=", .word "x", .sym "-", .num 1, .sym ")", .sym "||", .word "y", .sym ":=",
   .word "x"]

theorem seqPar_run :
    ((parseToksWith ["x"] seqParToks).toOption.bind fun prog =>
      prog.run 10 (initWith [(0, .int 5)])).map (fun s => (s 0, s 1)) =
      some (.int 5, .int 5) := by decide +kernel

/-- A process that is a probabilistic `if` owns what its branches assign, and a `||`
inside a branch is settled too. -/
theorem prob_par :
    ((parseToks [.word "if", .num 1, .sym "/", .num 2, .word "then", .word "x", .sym ":=", .num 1,
        .word "else", .sym "(", .word "x", .sym ":=", .num 2, .sym "||", .word "z", .sym ":=", .num 4,
        .sym ")", .word "fi", .sym "||", .word "y", .sym ":=", .num 3]).toOption.map fun prog =>
      (prog.runDist 20 init).map fun (s, w) => (s 0, s 1, s 2, w)) =
      some [(.int 1, .int 0, .int 3, 1 / 2), (.int 2, .int 4, .int 3, 1 / 2)] := by decide +kernel

/-- Two processes may not assign one variable, also when one is a probabilistic `if`. -/
theorem prob_same_variable :
    parseToks [.word "if", .num 1, .sym "/", .num 2, .word "then", .word "x", .sym ":=", .num 1,
        .word "fi", .sym "||", .word "x", .sym ":=", .num 3] matches .error _ := by decide +kernel

/-- With a clock, the composition finishes when both processes have: the one that
ticks twice decides the time. -/
def parTimeSrc : String := "(tick. tick. a:= 1) || (tick. b:= 2)"

def parTimeToks : Toks :=
  [.sym "(", .word "tick", .sym ".", .word "tick", .sym ".", .word "a", .sym ":=", .num 1,
   .sym ")", .sym "||", .sym "(", .word "tick", .sym ".", .word "b", .sym ":=", .num 2,
   .sym ")"]

theorem parTime_runT :
    ((parseToks parTimeToks).toOption.bind fun prog =>
      (prog.runT 10 ⟨init, 0⟩).map fun st => (st.mem 0, st.mem 1, st.t)) =
      some (.int 1, .int 2, 2) := by decide +kernel

/-! #### Concurrent assignments to items of one array -/

/-- Process 1 assigns items 0 and 1 of `A`, process 2 item `j`. Each sees the
other's items at their initial values. -/
def itemsSrc : String := "(A 0:= 5. A 1:= A 2) || (A j:= A 0. b:= A j)"

def itemsToks : Toks :=
  [.sym "(", .word "A", .num 0, .sym ":=", .num 5, .sym ".", .word "A", .num 1, .sym ":=",
   .word "A", .num 2, .sym ")", .sym "||", .sym "(", .word "A", .word "j", .sym ":=",
   .word "A", .num 0, .sym ".", .word "b", .sym ":=", .word "A", .word "j", .sym ")"]

/-- The result for each `j`: with `j = 1` the two processes assign one item, and
there is no poststate. Item 3 is outside the list, and nothing is assigned. -/
theorem items_run :
    [2, 1, 3].map (fun j => ((parseToksWith ["A", "j"] itemsToks).toOption.bind fun prog =>
      prog.run 30 (initWith [(0, .list [.int 7, .int 8, .int 9]), (1, .int j)])).map
        fun s => (s 0, s 2)) =
      [some (.list [.int 5, .int 9, .int 7], .int 7), none,
       some (.list [.int 5, .int 9, .int 9], .int 0)] := by decide +kernel

/-- Three processes: a clash of the last two is found, though the first has none. -/
def threeToks (k : ℕ) : Toks :=
  [.word "A", .num 0, .sym ":=", .num 1, .sym "||", .word "A", .num 1, .sym ":=", .num 1,
   .sym "||", .word "A", .num k, .sym ":=", .num 1]

theorem three_run :
    [2, 1, 0].map (fun k => ((parseToksWith ["A"] (threeToks k)).toOption.bind fun prog =>
      prog.run 60 (initWith [(0, .list [.int 0, .int 0, .int 0])])).map fun s => s 0) =
      [some (.list [.int 1, .int 1, .int 1]), none, none] := by decide +kernel

/-- The branch of a choice that clashes has no poststate, and the other one has its own. -/
theorem choice_clash :
    ((parseToksWith ["A"] [.sym "(", .word "A", .num 0, .sym ":=", .num 1, .word "or", .word "A",
        .num 1, .sym ":=", .num 1, .sym ")", .sym "||", .word "A", .num 0, .sym ":=", .num 2]).toOption.map
      fun prog => (prog.runAll 60 (initWith [(0, .list [.int 0, .int 0])])).map fun s => s 0) =
      some [.list [.int 2, .int 1]] := by decide +kernel

/-- What the clash was: the item that both processes assigned. -/
theorem three_clash :
    [2, 1, 0].map (fun k => ((parseSharing true ["A"] (threeToks k)).toOption.bind fun prog =>
      (prog.run 60 (initWith [(0, .list [.int 0, .int 0, .int 0])])).map fun s =>
        (s (prog.names.idxOf "#clash")))) =
      [some (.list []), some (.list [.int 0, .list [.int 1]]),
       some (.list [.int 0, .list [.int 0]])] := by decide +kernel

/-- An item assigned before the `||` is not a clash, also inside another `||`;
and assigning a local array of the same name is not assigning the outer one. -/
def nestedSrc : String :=
  "(A 0:= 1. (A 0:= 2 || A 1:= 3). new A:= [9;9;9] in A 2:= 0 end) || A 2:= 4"

def nestedToks : Toks :=
  [.sym "(", .word "A", .num 0, .sym ":=", .num 1, .sym ".", .sym "(", .word "A", .num 0,
   .sym ":=", .num 2, .sym "||", .word "A", .num 1, .sym ":=", .num 3, .sym ")", .sym ".",
   .word "new", .word "A", .sym ":=", .sym "[", .num 9, .sym ";", .num 9, .sym ";", .num 9,
   .sym "]", .word "in", .word "A", .num 2, .sym ":=", .num 0, .word "end", .sym ")",
   .sym "||", .word "A", .num 2, .sym ":=", .num 4]

theorem nested_run :
    ((parseToksWith ["A"] nestedToks).toOption.bind fun prog =>
      prog.run 60 (initWith [(0, .list [.int 0, .int 0, .int 0])])).map (fun s => s 0) =
      some (.list [.int 2, .int 3, .int 4]) := by decide +kernel

/-- A variable that is not an array still belongs to one process. -/
theorem same_variable :
    parseToks [.word "x", .sym ":=", .num 1, .sym "||", .word "x", .sym ":=", .num 1] matches
      .error _ := by decide +kernel

/-- An assignment to the whole array clashes with one to any item of it. -/
theorem whole_and_item :
    ((parseToksWith ["A"] [.word "A", .sym ":=", .sym "[", .num 1, .sym "]", .sym "||",
        .word "A", .num 0, .sym ":=", .num 1]).toOption.map fun prog =>
      (prog.run 60 (initWith [(0, .list [.int 0])])).isNone) = some true := by decide +kernel

/-! #### Probabilistic programs, Section 5.7 -/

/-- `if 1/3 then x:= 0 else x:= 1 fi`, the book's first example. -/
def probEx1Src : String := "if 1/3 then x:= 0 else x:= 1 fi"

def probEx1Toks : Toks :=
  [.word "if", .num 1, .sym "/", .num 3, .word "then", .word "x", .sym ":=", .num 0,
   .word "else", .word "x", .sym ":=", .num 1, .word "fi"]

/-- `x` is `0` with probability `1/3` and `1` with probability `2/3`, as
`Probabilistic.ex₁_zero` and `Probabilistic.ex₁_one` say. -/
theorem probEx1_dist :
    ((parseToks probEx1Toks).toOption.map fun prog =>
      (prog.runDist 10 init).map fun (s, w) => (s 0, w)) =
      some [(.int 0, 1 / 3), (.int 1, 2 / 3)] := by decide +kernel

/-- The book's "slightly more elaborate example": the first, then
`if x=0 then if 1/2 then x:= x+2 else x:= x+3 else if 1/4 then x:= x+4 else x:= x+5`. -/
def probEx2Src : String := "if 1/3 then x:= 0 else x:= 1 fi. if x = 0 then if 1/2 then x:= x+2 else x:= x+3 fi else if 1/4 then x:= x+4 else x:= x+5 fi fi"

def probEx2Toks : Toks :=
  [.word "if", .num 1, .sym "/", .num 3, .word "then", .word "x", .sym ":=", .num 0,
   .word "else", .word "x", .sym ":=", .num 1, .word "fi", .sym ".", .word "if", .word "x",
   .sym "=", .num 0, .word "then", .word "if", .num 1, .sym "/", .num 2, .word "then",
   .word "x", .sym ":=", .word "x", .sym "+", .num 2, .word "else", .word "x", .sym ":=",
   .word "x", .sym "+", .num 3, .word "fi", .word "else", .word "if", .num 1, .sym "/",
   .num 4, .word "then", .word "x", .sym ":=", .word "x", .sym "+", .num 4, .word "else",
   .word "x", .sym ":=", .word "x", .sym "+", .num 5, .word "fi", .word "fi"]

/-- Its distribution is the book's `(x′=2)/6 + (x′=3)/6 + (x′=5)/6 + (x′=6)/2`
(`Probabilistic.ex₂_eq`). -/
theorem probEx2_dist :
    ((parseToks probEx2Toks).toOption.map fun prog =>
      (prog.runDist 20 init).map fun (s, w) => (s 0, w)) =
      some [(.int 2, 1 / 6), (.int 3, 1 / 6), (.int 5, 1 / 6), (.int 6, 1 / 2)] := by
  decide +kernel

/-- "After execution of `P`, the average value of `e` is `(P. e)`": the average of
`x` is `4 + 2/3`, as `Probabilistic.avg_ex₂_x` proves. -/
theorem probEx2_average :
    ((parseToks probEx2Toks).toOption.map fun prog =>
      ((prog.runDist 20 init).map fun (s, w) => w * (s 0).toInt).sum) = some (4 + 2 / 3) := by
  decide +kernel

/-- `x:= rand 2. x:= x + rand 3`, with the book's fresh variable for the second
`rand` (Section 5.7, `RandomNumbers`). -/
def randSrc : String := "x:= rand 2. r:= rand 3. x:= x + r"

def randToks : Toks :=
  [.word "x", .sym ":=", .word "rand", .num 2, .sym ".", .word "r", .sym ":=",
   .word "rand", .num 3, .sym ".", .word "x", .sym ":=", .word "x", .sym "+", .word "r"]

/-- The probability that `x` ends as `1` is `1/3`, as in the book's
`(x′=0)/6 + (x′=1)/3 + (x′=2)/3 + (x′=3)/6`. -/
theorem rand_one :
    ((parseToks randToks).toOption.map fun prog =>
      (((prog.runDist 50 init).filter fun (s, _) => s 0 == .int 1).map (·.2)).sum) =
      some (1 / 3) := by decide +kernel

/-! #### A call `P i`, and `⊕` -/

/-- Dining philosopher `4` of Section 8.1.2 picks up two chopsticks, eats and puts them
down, as on Hehner's slides: `up i. up(i⊕1)`. Chopstick `4⊕1` is chopstick `0`. -/
def diningSrc : String :=
  "⊕ mod 5. up(i) ⇐ chopstick i:= 1 down(i) ⇐ chopstick i:= 0 \
  eat(i) ⇐ meals i:= chopstick i + chopstick(i⊕1) \
  P(i) ⇐ up i. up(i⊕1). eat i. down i. down(i⊕1) \
  chopstick:= [0;0;0;0;0]. meals:= [0;0;0;0;0]. P 4. up 2"

def diningToks : Toks :=
  [.sym "⊕", .word "mod", .num 5, .sym ".",
   .word "up", .sym "(", .word "i", .sym ")", .sym "<==", .word "chopstick", .word "i", .sym ":=", .num 1,
   .word "down", .sym "(", .word "i", .sym ")", .sym "<==", .word "chopstick", .word "i", .sym ":=", .num 0,
   .word "eat", .sym "(", .word "i", .sym ")", .sym "<==", .word "meals", .word "i", .sym ":=",
   .word "chopstick", .word "i", .sym "+", .word "chopstick", .sym "(", .word "i", .sym "⊕", .num 1, .sym ")",
   .word "P", .sym "(", .word "i", .sym ")", .sym "<==",
   .word "up", .word "i", .sym ".", .word "up", .sym "(", .word "i", .sym "⊕", .num 1, .sym ")", .sym ".",
   .word "eat", .word "i", .sym ".",
   .word "down", .word "i", .sym ".", .word "down", .sym "(", .word "i", .sym "⊕", .num 1, .sym ")",
   .word "chopstick", .sym ":=", .sym "[", .num 0, .sym ";", .num 0, .sym ";", .num 0, .sym ";", .num 0,
   .sym ";", .num 0, .sym "]", .sym ".",
   .word "meals", .sym ":=", .sym "[", .num 0, .sym ";", .num 0, .sym ";", .num 0, .sym ";", .num 0,
   .sym ";", .num 0, .sym "]", .sym ".", .word "P", .num 4, .sym ".", .word "up", .num 2]

theorem dining_run :
    ((parseToks diningToks).toOption.bind fun prog =>
      prog.run 100 init).map (fun s => (s 1, s 2)) =
      some (.list ([0, 0, 1, 0, 0].map .int), .list ([0, 0, 0, 0, 2].map .int)) := by decide +kernel

/-- The variables after a run of a source text, or the parser's message. -/
private def outcome (src : String) : Except String (Option String) :=
  (parseProgram src).map fun prog => (prog.run 100 init).map (renderState prog.names)

-- `P i` is `P(i)`, for each kind of atom, and the argument ends with the atom.
#guard [("i:= 3", "i"), ("ok", "7"), ("ok", "1.5"), ("ok", "⊤"), ("ok", "[1; 2]"), ("ok", "[]")].all fun (s, a) =>
  let prog := fun arg => outcome s!"P(k) ⇐ r:= k. ok {s}. P{arg}. t:= 1"
  prog s!" {a}" = prog s!"({a})" && (prog s!" {a}").toOption.join.isSome
#guard outcome "P(k) ⇐ r:= k P 1 or P 2" = outcome "P(k) ⇐ r:= k P(1) or P(2)"
#guard outcome "P(k) ⇐ r:= k. ok (P 1) || s:= 2" = .ok (some "k = 0, r = 1, s = 2")
#guard outcome "Q ⇐ P 1 P(k) ⇐ r:= k Q. s:= 2" = .ok (some "k = 0, r = 1, s = 2")
-- The main program may come right after a refinement that ends with a call.
#guard outcome "P(k) ⇐ r:= k Q ⇐ P 1 s:= 2. Q" = .ok (some "k = 0, r = 1, s = 2")
-- Recursion, and a check `√c` as the argument.
#guard outcome "F(k) ⇐ if k = 0 then r:= 1 else F(k-1). r:= r × k fi F 5" = .ok (some "k = 0, r = 120")
#guard outcome "P(k) ⇐ r:= k. ok c! 1. P √c" = .ok (some "k = 0, c = [1], r = ⊤")

-- One parameter and one atom only.
#guard outcome "P(k) ⇐ r:= k P" = .error "'P' takes 1 argument"
#guard outcome "P(k) ⇐ r:= k P. ok" = .error "'P' takes 1 argument"
#guard outcome "P(k) ⇐ r:= k P -1" = .error "'P' takes 1 argument"
#guard outcome "P(j, k) ⇐ r:= k P 1" = .error "'P' takes 2 arguments"
#guard ["P(k) ⇐ r:= k P 1 2", "P(k) ⇐ r:= k P 1 + 1", "P(k) ⇐ r:= k P even r", "P(k) ⇐ r:= k P P", "P ⇐ r:= 1 P 1"].all
  fun src => (parseProgram src).toOption.isNone
-- `Q R ⇐ ...` stays a call of `Q` and then a refinement of `R`.
#guard outcome "P ⇐ Q R ⇐ r:= 1 Q ⇐ R P" = .ok (some "r = 1")

-- `⊕` has the precedence of `+` and associates to the left; `(+)` is its ASCII spelling.
#guard outcome "⊕ mod 5. a:= 4⊕1. b:= 3⊕3⊕2. c:= 1 + 6⊕2×2. d:= 4⊕3 - 1. e:= 4⊕1 = 0. f:= 0-1⊕0" =
  .ok (some "a = 0, b = 3, c = 1, d = 1, e = ⊤, f = 4")
#guard outcome "⊕ mod 5 a:= 4⊕3" = outcome "(+) mod 5. a:= 4 (+) 3"
#guard outcome "⊕ mod 1. a:= 4⊕3" = .ok (some "a = 0")
-- It needs its declaration, one, first in the program, with a positive integer.
#guard outcome "a:= 4⊕1" = .error "⊕ needs a modulus: begin the program with ⊕ mod n, such as ⊕ mod 5"
#guard ["⊕ mod 0. a:= 1", "⊕ mod n. a:= 1", "⊕ mod -5. a:= 1", "⊕ mod 5.5 a:= 1", "⊕ 5. a:= 1", "⊕"].all
  fun src => outcome src = .error "the declaration of ⊕ is ⊕ mod n, with n a positive integer"
#guard ["a:= 1 ⊕ mod 5", "a:= 1. ⊕ mod 5", "⊕ mod 5. ⊕ mod 6. a:= 1", "⊕ mod 5", "⊕ mod 5. a:= ⊕ 1"].all
  fun src => (parseProgram src).toOption.isNone

-- A specification may use it, also as the first thing after the declaration.
#guard ["\n", ". ", " "].all fun sep =>
  outcome s!"⊕ mod 5{sep}x′ = y⊕1 ⇐ x:= y⊕1. ok\ny:= 4. x' = y (+) 1. x:= x⊕3" = .ok (some "x = 3, y = 4")
#guard outcome "⊕ mod 5\nx = 0. y:= 4⊕2\nx = 0 ⇐ ok" = .ok (some "y = 1")
#guard (outcome "x′ = y⊕1 ⇐ x:= 1") matches .error _
-- Lines do not matter to a declaration or a call, and a name with no refinement is reported.
#guard outcome "-- five\n⊕ mod 5\nP(k) ⇐ r:= k\nP 3\n" = .ok (some "k = 0, r = 3")
-- A line break does not end an expression, so after `1⊕1` a name on the next line is an index.
-- The argument of `P 1` is one atom, so after it the next line is the main program.
#guard (outcome "⊕ mod 5\nx:= 1⊕1\ny:= 2").toOption.isNone
#guard outcome "⊕ mod 5\nQ ⇐ x:= 1⊕1. ok\ny:= 2. Q" = .ok (some "x = 2, y = 2")
#guard outcome "P(k) ⇐ r:= k\nQ ⇐ P 1\ns:= 2. Q" = .ok (some "k = 0, r = 1, s = 2")
#guard ["P 2", "x:= 1. P x. ok", "P x || ok", "P x or ok"].all fun src => outcome src = .error (unrefined "P")

/-! #### Logarithm and floor

The time bound of slide 56 of the fast exponentiation lecture, `t′ ≤ t + log y`,
needs both. `floor (log y)` is computed on whole numbers, so the kernel checks it;
`log y` is on `Float`, so `#guard` does. -/

/-- The fast exponentiation of Section 4.2.2, counting its time in `t`, and the check
that the time is `floor (log y)`. -/
def fastExpSrc : String :=
  "k:= y. z:= 1. while y > 0 do if y mod 2 = 1 then z:= z × x. y:= y-1 else ok fi. \
  if y > 0 then x:= x × x. y:= y div 2. t:= t+1 else ok fi od. b:= t = floor (log k)"

def fastExpToks : Toks :=
  [.word "k", .sym ":=", .word "y", .sym ".", .word "z", .sym ":=", .num 1, .sym ".",
   .word "while", .word "y", .sym ">", .num 0, .word "do",
     .word "if", .word "y", .word "mod", .num 2, .sym "=", .num 1, .word "then",
       .word "z", .sym ":=", .word "z", .sym "*", .word "x", .sym ".",
       .word "y", .sym ":=", .word "y", .sym "-", .num 1, .word "else", .word "ok", .word "fi", .sym ".",
     .word "if", .word "y", .sym ">", .num 0, .word "then",
       .word "x", .sym ":=", .word "x", .sym "*", .word "x", .sym ".",
       .word "y", .sym ":=", .word "y", .word "div", .num 2, .sym ".",
       .word "t", .sym ":=", .word "t", .sym "+", .num 1, .word "else", .word "ok", .word "fi",
   .word "od", .sym ".",
   .word "b", .sym ":=", .word "t", .sym "=", .word "floor", .sym "(", .word "log", .word "k", .sym ")"]

/-- `2^13 = 8192` in time `3 = floor (log 13)`. -/
theorem fastExp_run :
    ((parseToksWith ["x", "y"] fastExpToks).toOption.bind fun prog =>
      prog.run 100 (initWith [(0, .int 2), (1, .int 13)])).map (fun s => (s 3, s 4, s 5)) =
      some (.int 8192, .int 3, .bool true) := by decide +kernel

/-- The value of an expression, with `A = [3; 8]`, `y = 8` and every other variable `0`. -/
private def valueOf (src : String) : Except String Value :=
  (parseExpression ["A", "y"] src).map fun (e, _) =>
    e.eval (initWith [(0, .list [.int 3, .int 8]), (1, .int 8)])

-- `floor`: down, also below `0`; an integer is its own floor.
#guard ["floor (7/2)", "floor (-1.5)", "floor (0-0.25)", "floor 2.0", "floor y", "floor (0-3)",
    "floor 16777216.0", "floor 0.0", "floor (1/0)"].map valueOf =
  [3, -2, -1, 2, 8, -3, 16777216, 0, 0].map fun k => .ok (.int k)

-- `log` is a real, exact on powers of two, also of reals and below `1`.
#guard ["log y", "log 1", "log 0.25", "log 8.0", "log (2^200)"].map valueOf =
  [3, 0, -2, 3, 200].map fun k => .ok (.real (Real32.ofInt k))
#guard ["2.8 < log 7", "log 7 < 2.81", "2 ≤ log 7", "¬(3 ≤ log 7)", "log y = 3", "log 7 ≠ 3", "log 0.3 < 0-1", "0-2 < log 0.3"].all
  fun e => valueOf e = .ok (.bool true)

-- What has no logarithm has `0`, as division by `0` has.
#guard ["log 0", "log (0-8)", "log (0-8.0)", "log ⊤", "log A"].all fun e => valueOf e = .ok (.real 0)
#guard ["floor (log 0)", "floor (log (0-8))"].all fun e => valueOf e = .ok (.int 0)

-- `log` never rounds up to the next integer, so an integer is at most `log n` just when
-- it is at most `floor (log n)`, and the two ways to the floor agree.
#guard (List.range 60).all fun i => [2 ^ i - 1, 2 ^ i, 2 ^ i + 1].all fun n =>
  let v := Value.int (n : ℕ)
  (Value.real v.log).floor = v.floorLog && v.floorLog = Nat.log2 n
#guard [0x3effffff, 0x3f7fffff, 0x3fffffff, 0x40ffffff, 1, 0x7f7fffff].all fun x =>
  (Value.real (Value.real x).log).floor = (Value.real x).floorLog

-- Each function takes the whole application after it, and binds tighter than `^`.
#guard valueOf "log A 1" = valueOf "log (A 1)"
#guard valueOf "floor log A 1 + 1" = .ok (.int 4)
#guard valueOf "floor (log y)^2" = .ok (.int 9)
#guard valueOf "-floor (log y)" = .ok (.int (-3))
#guard valueOf "log log 16" = .ok (.real (Real32.ofInt 2))

-- Neither is a name: not of a variable, a parameter, a specification or a channel.
#guard ["log:= 1", "floor:= 1", "a:= log", "a:= y log", "new log := 1 in ok end", "log ⇐ ok",
    "P(floor) ⇐ ok P(1)", "log! 1", "floor?", "a:= √log"].all
  fun src => (parseProgram src).toOption.isNone
#guard !validName "log" && !validName "floor" && validName "logs" && validName "floor1"

/-! #### Exact rationals -/

/-- The fast exponentiation of Section 4.2 with `x = 2/3` and `y = 5`: the invariant
`z × x^y` is kept with no rounding, so `z = 32/243`. -/
theorem fastExp_rat :
    ((parseToksWith ["x", "y"] fastExpToks).toOption.bind fun prog =>
      prog.run 100 (initWith [(0, .rat (2 / 3)), (1, .int 5)])).map (fun s => (s 1, s 3)) =
      some (.int 0, .rat (32 / 243)) := by decide +kernel

/-- `x:= 1/3. y:= x + x + x. z:= 1.5`: a third is a third, three of them are the
integer `1`, and `1.5` is `3/2`. -/
theorem third_run :
    ((parseToks [.word "x", .sym ":=", .num 1, .sym "/", .num 3, .sym ".",
      .word "y", .sym ":=", .word "x", .sym "+", .word "x", .sym "+", .word "x", .sym ".",
      .word "z", .sym ":=", .real 15 1]).toOption.bind fun prog => prog.run 10 init).map
        (fun s => (s 0, s 1, s 2)) =
      some (.rat (1 / 3), .int 1, .rat (3 / 2)) := by decide +kernel

-- Arithmetic is exact, and a result that is a whole number is an integer.
#guard ["1/3 + 1/6", "1/3 - 1/2", "2/3 × 3/4", "(1/2)/(1/3)", "(2/3)^3", "(1/2)^0", "-(1/3)", "1/(-3)",
    "4/2", "0.1 + 0.2", "1.50", "3.0", "-1.5", "10^30/(10^30+1)", "1/0", "(1/2)/0"].map
    (fun e => (valueOf e).map Value.render) =
  ["1/2", "-1/6", "1/2", "3/2", "8/27", "1", "-1/3", "-1/3", "2", "3/10", "3/2", "3", "-3/2",
    "1000000000000000000000000000000/1000000000000000000000000000001", "0", "0"].map .ok

-- Comparisons are exact, also of numbers that no single-precision number tells apart,
-- and a whole quotient is an integer for `mod`, `div` and an index.
#guard ["1/3 < 0.34", "0.33 < 1/3", "1/3 ≤ 2/6", "1/3 ≥ 2/6", "1/2 > 1/3", "1/3 = 2/6", "1/3 ≠ 0.333333",
    "¬(1/3 < 1/3)", "10^30/(10^30+1) < 1", "[1/2; 2] = [2/4; 4/2]", "(y/2) mod 3 = 1", "(y/2) div 3 = 1",
    "A (y/8) = 8", "0.1 + 0.2 = 0.3"].all fun e => valueOf e = .ok (.bool true)

-- `floor` and `log` of a rational. A logarithm is rounded, and so is what is made from
-- it, but it is compared exactly with a rational.
#guard ["floor (-(1/3))", "floor (10^30/3)", "floor (log (1/3))", "floor (log (10/3))",
    "floor (log (1/8))", "floor (log ((2^90-1)/2^90))", "floor (log ((2^90+1)/2^90))", "floor (log (-1/2))"].map valueOf =
  [-1, 333333333333333333333333333333, -2, 1, -3, -1, 0, 0].map fun k => .ok (.int k)
#guard ["log 8 / 2 = 1.5", "1.5 = log 8 / 2", "log 8 / 2 ≤ 3/2", "¬(log 8 / 2 < 3/2)", "log 3 < 1.6",
    "1.58 < log 3", "log (1/3) = -(log 3)", "log 8 + 1/2 = 3.5", "log 3 ≠ 8/5"].all fun e => valueOf e = .ok (.bool true)

-- The nearest single-precision number to a rational is the one b4's literal has, and a
-- single-precision number is its own nearest.
#guard ([(1, 1), (15, 1), (1, 1), (333, 3), (16777217, 1), (314159265, 8), (1, 20),
    (7, 46), (71, 47), (1, 45), (1, 40)] : List (ℕ × ℕ)).all
  fun (m, e) => Real32.ofRat (mkRat m (10 ^ e)) = (Float32.ofScientific m true e).toBits
#guard [0x3EAAAAAB, 0xBEAAAAAB, 0x7F7FFFFF, 0x00800000, 0x3F800001, 0xC0490FDB].all fun x =>
  (Real32.toRat? x).map Real32.ofRat = some x
-- A tie goes to the even number, and anything above a tie goes up.
#guard [(2 ^ 24 + 1 : ℚ), 2 ^ 24 + 1 + 1 / 2 ^ 80, 1 / 3].map Real32.ofRat =
  [0x4B800000, 0x4B800001, 0x3EAAAAAB]
-- The smallest reals have fewer bits, and are rounded once too: at, above and below a tie,
-- to an even and from an odd number, up to the first real with all its bits, and below 0.
#guard [(1 / 2 ^ 150 : ℚ), 1 / 2 ^ 150 + 1 / 2 ^ 175, 1 / 2 ^ 150 - 1 / 2 ^ 175, 3 / 2 ^ 150, 5 / 2 ^ 150,
    5 / 2 ^ 150 + 1 / 2 ^ 300, (2 ^ 24 - 1) / 2 ^ 150, (2 ^ 24 - 1) / 2 ^ 150 - 1 / 2 ^ 300,
    -(1 / 2 ^ 150 + 1 / 2 ^ 175)].map Real32.ofRat =
  [0, 1, 0, 2, 2, 3, 0x00800000, 0x007FFFFF, 0x80000001]
#guard [0x00000001, 0x007FFFFF, 0x80000001].all fun x => (Real32.toRat? x).map Real32.ofRat = some x
#guard valueOf "log 2 * (1/2^150 + 1/2^175) > 0" = .ok (.bool true)
-- The tie above the greatest real goes to the infinity, and what is below it does not.
#guard [(2 ^ 128 : ℚ), 2 ^ 128 - 2 ^ 103, 2 ^ 128 - 2 ^ 103 - 1 / 3].map Real32.ofRat =
  [0x7F800000, 0x7F800000, 0x7F7FFFFF]

-- The parser's other reading, for b4: single-precision numbers.
#guard ["1/3", "1.5", "4/2"].map (fun e => (parseExpression [] e true).map fun (e, _) => e.eval init) =
  [0x3EAAAAAB, 0x3FC00000, 0x40000000].map fun x => .ok (.real x)

-- `if a/b then` is still the probabilistic choice, in a loop body too.
#guard ["if 1/3 then x:= 1 else x:= 2 fi", "do if 1/3 then x:= 1 else x:= 2 fi. exit od"].all fun src =>
  (parseProgram src).toOption.any fun prog =>
    ((prog.runDist 20 init).map fun (s, w) => (s 0, w)) = [(.int 1, 1/3), (.int 2, 2/3)]

/-- The self-test the binary runs: each demonstration's name, source, and the
tokens the theorems above are stated of. -/
def selfTests : List (String × String × Toks) :=
  [("sumTo", sumToSrc, sumToToks), ("backtrack", backtrackSrc, backtrackToks),
   ("arrays", arraysSrc, arraysToks), ("listSum", listSumSrc, listSumToks),
   ("exitLoop", exitLoopSrc, exitLoopToks), ("deepExit", deepExitSrc, deepExitToks),
   ("forLoop", forLoopSrc, forLoopToks), ("gcd", gcdSrc, gcdToks), ("swap", swapSrc, swapToks), ("specs", specsSrc, specsToks),
   ("sort", sortSrc, sortToks), ("subset", subsetSrc, subsetToks),
   ("even", evenSrc, evenToks), ("parity", paritySrc, parityToks), ("channel", channelSrc, channelToks),
   ("parSwap", parSwapSrc, parSwapToks), ("seqPar", seqParSrc, seqParToks),
   ("parTime", parTimeSrc, parTimeToks),
   ("items", itemsSrc, itemsToks), ("nested", nestedSrc, nestedToks), ("probEx1", probEx1Src, probEx1Toks),
   ("probEx2", probEx2Src, probEx2Toks), ("rand", randSrc, randToks),
   ("fastExp", fastExpSrc, fastExpToks), ("dining", diningSrc, diningToks)]

end Demo

end Aptop.ProgramTheory.Interpreter.Lang
