import Aptop.ProgramTheory.B4Lang
import Aptop.ProgramTheory.Alloc
import Aptop.ProgramTheory.B4Listing
import Aptop.ProgramTheory.InterpreterSpec
import Aptop.ProgramTheory.InterpreterTrace

/-!
# `interp`: running programs of the aPToP interpreter from a shell

A thin command-line wrapper over `Aptop.ProgramTheory.Interpreter`. It parses a
program in the concrete syntax of `Interpreter.Lang`, runs it with `run` (one
poststate, the deterministic fragment) or searches with `runAll` (every
poststate, so a choice can backtrack), with `runT`/`runAllT` in place of those on
a state with a clock, and prints the final state. No semantics lives here: the
parser, the interpreter and their theorems are in the library, and this file is
argument handling and printing.

The Verso blueprint generator is `AptopMain`; this is a separate executable and
does not touch it.
-/

open Aptop.ProgramTheory.Interpreter
open Aptop.ProgramTheory.Interpreter.Lang
open Aptop.ProgramTheory.Interpreter.Timed (TState runT runAllT renderTime)
open Aptop.ProgramTheory.Interpreter.Demo (Toks)

/-- What the command line asked for. -/
structure Options where
  /-- The file to read the program from; standard input when absent. -/
  file : Option String := none
  /-- A built-in demonstration program to run instead of reading one. -/
  demo : Option String := none
  /-- Initial values, as a name and the text of an expression, in the order given. -/
  sets : List (String × String) := []
  /-- The execution fuel. -/
  fuel : Nat := 1000
  /-- Search for every poststate instead of running once. -/
  all : Bool := false
  /-- Run on a state with a clock, and print the time. -/
  timed : Bool := false
  /-- List the open actions of the run as they happen; `timed` is then set too. -/
  trace : Bool := false
  /-- Compute the distribution of the final states. -/
  dist : Bool := false
  /-- Run as a network of communicating processes. -/
  net : Bool := false
  /-- Compile to b4 and run there. -/
  b4 : Bool := false
  /-- Print the b4 code the program compiles to instead of running it. -/
  b4Code : Bool := false
  /-- Test each call of a specification that is an expression. -/
  check : Bool := false
  /-- Check the tokenizer against the token lists the parser theorems use. -/
  selftest : Bool := false
  /-- Print the grammar. -/
  grammar : Bool := false
  /-- Print the usage message. -/
  help : Bool := false
  /-- The seed of `--b4`'s probabilistic choices; from the clock when absent. -/
  seed : Option Nat := none

/-- How to call it. -/
def usage : String :=
"interp — run a program in the programming notation of aPToP

usage: interp [options] [file]

  file               read the program from this file (default: standard input)
  --demo=NAME        run a demonstration program (with sample inputs, which
                     --NAME=EXP overrides): sumTo, backtrack, arrays,
                     listSum, exitLoop, deepExit, forLoop, gcd, swap, sort,
                     specs, subset, even,
                     channel, parSwap, seqPar, parTime, probEx1, probEx2, rand, fastExp,
                     dining,
                     and the networks sendRecv, buffer, deadlock, doubler,
                     pipeline, poll
  --NAME=EXP         the initial value of variable NAME, an expression such as
                     --n=10 or --L=[3;1;2] (every other variable starts at 0)
  --fuel=K           execution fuel (default 1000)
  --all              search for every poststate (runAll) rather than run once
  --timed            run on a state with a clock and print the final time;
                     `tick` advances it and a false `assert` waits until \u221e;
                     with --all, search on the clock (runAllT)
  --trace            run as --timed does, and first list the open actions of the
                     run (P ⇐ open uses (x)): when each starts, its arguments,
                     and the values that it uses
  --dist             compute the distribution of the final states (Section 5.7):
                     each with its probability, and the probability of none
  --b4               compile to the b4 virtual machine and run there (a network
                     on a swarm of b4 machines): ok, tick, x:= e, if, while,
                     do/exit and for loops, new, simultaneous assignment,
                     specifications with parameters and recursion, c! e, c?,
                     a || of processes, arrays (A i, A i j, A i:= e, A:= [..],
                     #A; each array keeps its length), backtracking (P or Q,
                     ensure c) and probabilistic choice (if a/b then, rand n)
                     in a program without ||, on 32-bit integers; log only
                     as floor (log e), of an integer e
  --b4-code          print the b4 code of --b4, in b4's assembly language, and do
                     not run it
  --seed=K           the seed of --b4's probabilistic choices (default: the
                     clock)
  --net              run as a network of communicating processes (Chapter 9),
                     as is done anyway when the program has channels and a ||:
                     each process has its own variables, communicates only on
                     channels, and a message takes one unit of time; two may
                     assign different items of one array
  --check            test the run: each call of a specification such as
                     z' = z*x^y must end in a state that satisfies it (not for
                     a network, and not with --b4 or --b4-code)
  --selftest         check the tokenizer against the proved token lists
  --grammar          print the grammar of the concrete syntax
  --help             print this message

exit status: 0 success, 1 bad usage or parse error, 2 no poststate,
3 self-test failure, 4 a call that does not satisfy its specification."

/-- The grammar of the concrete syntax. -/
def grammarText : String :=
"file      := ('⊕' 'mod' integer '.'?)? (name params? '⇐' (program | open) | spec '⇐' program | program)*   -- '⊕ mod n' declares ⊕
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
           | 'if' exp 'then' program ('else' program)? 'fi'   -- 'if a/b then': a choice
                                                            -- taken with probability a/b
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
imp       := disj (('⇒' | '->' | '<-') imp)?   -- '<-' before a digit is '<' '-'
disj      := conj ('∨' conj)*
conj      := neg (('∧' | 'and') neg)*
neg       := 'not' neg | cmp
cmp       := sum (('=' | '≠' | '<' | '≤' | '>' | '≥') sum)?
sum       := prod (('+' | '-' | '⊕') prod)*
prod      := unary (('×' | '*' | '/' | 'div' | 'mod') unary)*   -- '/' is exact: 1/3, and 4/2 = 2
unary     := ('-' | '¬' | '#' | 'even' | 'odd') unary | pow   -- even x is x mod 2 = 0
pow       := app ('^' unary)?
app       := ('log' | 'floor') app | atom atom*
atom      := integer | real | '⊤' | '⊥' | name | '(' exp ')'   -- real: 1.5, which is 3/2
           | '[' ']' | '[' exp (';' exp)* ']'
           | 'if' exp 'then' exp 'else' exp 'fi'
           | '√' name

A file is a list of refinements P ⇐ ... and a main program; with no main
program the first specification is run. A specification's name on the right of
a refinement is a call, and may be recursive. A specification may
stand for itself, with no name, on the left of ⇐ and as a call:
  y>0 ⇒ z' = z×x^y ⇐ z:= z×x. y:= y-1. z' = z×x^y
z' (or z′) is the final value of z, and has a meaning only there. Two
specifications are the same when their texts are, up to spaces and the ASCII
spellings. Begin one on a line of its own, or after '.' or '⇐' or a word such as
'then'; it ends with its line, unless the line ends or the next begins with an
operator. A call with no primed name needs a '.' before it when the line before
ends in an expression. An 'if' as a statement is a program, unless its condition has
a primed name or it is refined as a whole. A specification that is called must have a refinement. --check tests
that each call of one ends in a state that satisfies it. 'do ... od' is the exit-loop:
'exit n when b' leaves n loops. 'for i:= m;..n do P od' runs i from m to n-1.
A specification with parameters, P(x, y) ⇐ ..., is called as P(e, f); the
arguments are computed first and bound as locals, which the body may not assign.
With one parameter, P i is P(i): the argument is the one atom after the name.
P(i) ⇐ open uses (x, A i) assigns (y) names an action and gives it no body: it may
change y, and nothing else. In a run it changes nothing, which that permits, but
for P || Q it assigns y. A program after it says what else is known, such as its
time: P ⇐ open. tick. On one line P ⇐ open i:= e assigns to an array named open, so
begin the main program on a new line. --trace prints when each open action happens. The words
open, uses and assigns stay free for variables: 'open' has this meaning only
right after ⇐, in a program that does not use it as a name.
P || Q is concurrent composition: it binds tighter than '.' and looser than
'or'; each process owns the variables it may assign, may not assign the
other's, and sees the other's only at their initial values. On the clock it
finishes when both have. The items of an array count as separate variables:
A i:= e || A j:= f is allowed when i ≠ j, and has no poststate when i = j. A search
(--all, --dist) goes on with its other branches.
'if a/b then P else Q fi' is probabilistic (Section 5.7): P with probability a/b.
'x:= rand n' gives x each of 0,..n with probability 1/n. --dist prints the
distribution of the final states.
A name written c! e or c? is a channel: c! e outputs, c? inputs (waiting for a
message), c is the last message input and √c says one is waiting. The channel's
script is the list variable c: --keyboard=[3;4] supplies input, and a channel
written to prints as the list of its messages.
A program with channels and a || (or any program, with --net) is a network
(Chapter 9): the processes of the main ||, each parenthesized, run concurrently,
each with its own variables, and communicate only on channels, each written by
one process; a message arrives one unit of time after it is sent. A run prints
the final variables, the time, and each channel's messages with the times they
were sent. Two processes may assign items of one array, each in its own copy: the
final array has the items each assigned, and if two assigned the same item there is
no poststate. A || inside a process may not do so. When every unfinished process
waits for input that never comes, it is a deadlock, and the time is ∞.

Values are rationals, binaries (⊤, ⊥) and lists ([3; 1; 2]); a variable never
assigned is 0. '.' is sequential composition and binds loosest, so
  s:= 0 or s:= 1. ensure s = 1
is the choice followed by the ensure, as in Section 5.4.0. Juxtaposition is
indexing: A i is item i of list A, counting from 0, and A i:= e is the book's
A:= i→e | A. '+' adds numbers and catenates lists; #L is the length of L.
a⊕b is (a+b) mod n, for a program that begins with its n, such as ⊕ mod 5.
ASCII spellings: <== => \\/ /\\ != <= >= * (+) true false; ⧧ is accepted for ≠.
¬ binds tightest, as in the book; the word 'not' binds looser than a
comparison. Numbers are exact rationals, printed as fractions: 1.5 is 3/2. log x is
the binary logarithm, a rounded number (IEEE single; 0 when x is not positive), and so
is what is computed from it. With --b4 every number that is not an integer is one.
floor x rounds down to an integer; floor (log x) does not round first, so it is
exact. log and floor cannot name variables.
even x and odd x are x mod 2 = 0 and x mod 2 = 1, unless the program uses
the word anywhere as a name. A comment runs from -- to the end of the line."

/-- The text of an option after its `--name=` prefix. -/
private def optValue (a : String) (n : Nat) : String := String.ofList (a.toList.drop n)

private def parseIntArg (name s : String) : Except String Int :=
  match s.toInt? with
  | some k => .ok k
  | none => .error s!"the value of {name} must be an integer, not '{s}'"

/-- Read the command line. -/
def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | a :: rest, o =>
    if a == "--help" || a == "-h" then parseArgs rest { o with help := true }
    else if a == "--all" then parseArgs rest { o with all := true }
    else if a == "--timed" then parseArgs rest { o with timed := true }
    else if a == "--trace" then parseArgs rest { o with trace := true, timed := true }
    else if a == "--dist" then parseArgs rest { o with dist := true }
    else if a == "--net" then parseArgs rest { o with net := true }
    else if a == "--b4-code" then parseArgs rest { o with b4Code := true }
    else if a == "--b4" then parseArgs rest { o with b4 := true }
    else if a == "--check" then parseArgs rest { o with check := true }
    else if a == "--selftest" then parseArgs rest { o with selftest := true }
    else if a == "--grammar" then parseArgs rest { o with grammar := true }
    else if a.startsWith "--demo=" then parseArgs rest { o with demo := some (optValue a 7) }
    else if a.startsWith "--seed=" then
      match parseIntArg "--seed" (optValue a 7) with
      | .ok k => if k < 0 then .error "the seed must not be negative"
                 else parseArgs rest { o with seed := some k.toNat }
      | .error e => .error e
    else if a.startsWith "--fuel=" then
      match parseIntArg "--fuel" (optValue a 7) with
      | .ok k => if k < 0 then .error "the fuel must not be negative"
                 else parseArgs rest { o with fuel := k.toNat }
      | .error e => .error e
    else if a.startsWith "--" && a.contains '=' then
      let body := optValue a 2
      let name := String.ofList (body.toList.takeWhile (· != '='))
      let val := String.ofList ((body.toList.dropWhile (· != '=')).drop 1)
      parseArgs rest { o with sets := o.sets ++ [(name, val)] }
    else if a.startsWith "-" then .error s!"unknown option '{a}'"
    else
      match o.file with
      | none => parseArgs rest { o with file := some a }
      | some _ => .error "give at most one program file"

/-- Initial values for the demonstrations that need input; a value given on the
command line overrides one of these. -/
def demoDefaults : String → List (String × String)
  | "sumTo" => [("n", "10")]
  | "forLoop" => [("n", "10")]
  | "gcd" => [("x", "12"), ("y", "18")]
  | "sort" => [("n", "6"), ("A", "[5;3;9;1;4;2]")]
  | "listSum" => [("L", "[3;4;5]")]
  | "exitLoop" => [("n", "5")]
  | "swap" => [("x", "1"), ("y", "2")]
  | "fastExp" => [("x", "2"), ("y", "13")]
  | "specs" => [("x", "3"), ("y", "4")]
  | "even" => [("c", "[7]")]
  | "channel" => [("c", "[3;4;5]")]
  | "doubler" => [("c", "[1;2;5]")]
  | "subset" => [("n", "6"), ("A", "[3;34;4;12;5;2]"), ("X", "[0;0;0;0;0;0]"), ("t", "9")]
  | _ => []

/-- The demonstration programs that can be named on the command line: their
sources, which the self-test checks tokenize to the token lists the theorems of
`Lang.Demo` are stated of. -/
def demoSrc : String → Option String
  | "sumTo" => some Lang.Demo.sumToSrc
  | "backtrack" => some Lang.Demo.backtrackSrc
  | "arrays" => some Lang.Demo.arraysSrc
  | "sort" => some Lang.Demo.sortSrc
  | "subset" => some Lang.Demo.subsetSrc
  | "listSum" => some Lang.Demo.listSumSrc
  | "exitLoop" => some Lang.Demo.exitLoopSrc
  | "deepExit" => some Lang.Demo.deepExitSrc
  | "forLoop" => some Lang.Demo.forLoopSrc
  | "gcd" => some Lang.Demo.gcdSrc
  | "swap" => some Lang.Demo.swapSrc
  | "specs" => some Lang.Demo.specsSrc
  | "even" => some Lang.Demo.evenSrc
  | "channel" => some Lang.Demo.channelSrc
  | "parSwap" => some Lang.Demo.parSwapSrc
  | "seqPar" => some Lang.Demo.seqParSrc
  | "parTime" => some Lang.Demo.parTimeSrc
  | "probEx1" => some Lang.Demo.probEx1Src
  | "probEx2" => some Lang.Demo.probEx2Src
  | "rand" => some Lang.Demo.randSrc
  | "fastExp" => some Lang.Demo.fastExpSrc
  | "dining" => some Lang.Demo.diningSrc
  | "sendRecv" => some Lang.Demo.sendRecvSrc
  | "buffer" => some Lang.Demo.bufferSrc
  | "deadlock" => some Lang.Demo.deadlockSrc
  | "doubler" => some Lang.Demo.doublerSrc
  | "pipeline" => some Lang.Demo.pipelineSrc
  | "poll" => some Lang.Demo.pollSrc
  | _ => none

/-- Read the program text. -/
def readSource (o : Options) : IO (Except String String) := do
  match o.file with
  | some f =>
    try
      return .ok (← IO.FS.readFile f)
    catch e =>
      return .error s!"cannot read '{f}': {e}"
  | none => return .ok (← (← IO.getStdin).readToEnd)

/-- The initial state: the names given on the command line are the first in the
table, so they print first, and each is set to the value of its expression. With
`float`, numbers are b4's. -/
def initialState (names : List String) (sets : List (String × String)) (float : Bool := false) :
    Except String (List String × St) := do
  let mut names := names
  let mut s := init
  for (w, src) in sets do
    let (x, ns) := intern w names
    let (e, ns) ← (parseExpression ns src float).mapError fun m => s!"the value of {w}: {m}"
    names := ns
    s := Function.update s x (e.eval s)
  return (names, s)

/-- Collect equal states of a distribution, comparing them on the variables
the program has. -/
def collect (n : ℕ) (d : List (St × ℚ)) : List (St × ℚ) :=
  d.foldl (fun acc (s, w) =>
    let key := (List.range n).map s
    match acc.findIdx? fun (t, _) => (List.range n).map t == key with
    | some i => acc.modify i fun (t, v) => (t, v + w)
    | none => acc ++ [(s, w)]) []

/-- The final states of a program, run in the mode that `report` runs it in. -/
def finalStates (o : Options) (names : List String) (st : St) (prog : Program) : List St :=
  let arr : Array Value := Array.ofFn (n := names.length) fun i => st i.1
  if o.dist then (prog.runDist o.fuel st).map (·.1)
  else if o.timed && o.all then (prog.runAllT o.fuel ⟨st, 0⟩).map (·.mem)
  else if o.all then prog.runAll o.fuel st
  else if o.timed then ((prog.runTFast o.fuel (arr, 0)).map fun r => toFun r.1).toList
  else ((prog.runFast o.fuel arr).map toFun).toList

/-- The item of an array that two processes of a `||` both assign, if a run finds
one. The program is run in the same mode as `report` runs it, but it goes on
after the clash, so that the final state can say what it was. -/
def findClash (o : Options) (setNames : List String) (ts : Toks) : Option String := do
  let prog ← (parseSharing true setNames ts).toOption
  if !prog.names.contains "#clash" then none
  let (names, st) ← (initialState prog.names o.sets).toOption
  (finalStates o names st prog).findSome? (clashIn prog.names)

/-- What the command line prints for a run, and its exit status. -/
structure Report where
  /-- Standard output, line by line. -/
  out : List String := []
  /-- Standard error, line by line. -/
  err : List String := []
  /-- The exit status. -/
  code : UInt32 := 0
  deriving BEq

/-- Run a program and say what it reaches. A clash (`findClash`) is one way to have
no final state. So it takes the place of the message that there is none; and when a
search has found others, they are all given, and a note says why a branch has none. -/
def report (o : Options) (names : List String) (st : St) (prog : Program) (clash : Option String)
    (actions : List Action := []) : Report :=
  let shown (s : St) : String := renderState names s
  let found (lines : List String) : Report :=
    ⟨lines, (clash.map fun i => s!"interp: note: a branch has no poststate, because both \
      processes of a || assign {i}").toList, 0⟩
  let none' (why : String) : Report :=
    ⟨[], [match clash with
      | some i => s!"interp: both processes of a || assign {i}"
      | none => "interp: no poststate — " ++ why], 2⟩
  let search := "the program has none, or the fuel ran out"
  -- The deterministic runs use the array interpreters, which compute what `run`
  -- and `runT` compute (`Program.runFast_eq`, `Program.runTFast_eq`).
  let arr : Array Value := Array.ofFn (n := names.length) fun i => st i.1
  if o.dist then
    if o.timed || o.all then
      ⟨[], ["interp: --dist cannot be combined with --timed or --all"], 1⟩
    else
    let d := collect names.length (prog.runDist o.fuel st)
    let lost := 1 - mass d
    let lines := d.map (fun (s, w) => s!"{w}: {shown s}") ++ if lost == 0 then [] else
      [s!"{lost}: no final state (no termination within the fuel, or a failed ensure\
        {if clash.isSome then ", or a clash" else ""})"]
    { found lines with code := if d.isEmpty then 2 else 0 }
  else if o.timed && o.all then
    match prog.runAllT o.fuel ⟨st, 0⟩ with
    | [] => none' search
    | results => found (results.map fun r => s!"{shown r.mem}, time = {renderTime r.t}")
  else if o.trace then
    -- The state is the one `runTFast` reaches (`Program.runTraced_eq`).
    match prog.runTraced actions o.fuel (arr, 0) with
    | some ((r, t), events) =>
      { found (events.map (fun (t, a) => s!"{renderTime t}: {a}") ++
          [s!"{shown (toFun r)}, time = {renderTime t}"]) with
        err := if events.isEmpty then ["interp: note: the run does no open action, so there is \
          no trace"] else [] }
    | none => none' "the program has none (a failed `ensure`), the fuel \
        ran out, or the branch the deterministic interpreter chose failed (try --timed --all)"
  else if o.timed then
    match prog.runTFast o.fuel (arr, 0) with
    | some (r, t) => found [s!"{shown (toFun r)}, time = {renderTime t}"]
    | none => none' "the program has none (a failed `ensure`), the fuel \
        ran out, or the branch the deterministic interpreter chose failed (try --all)"
  else if o.all then
    match prog.runAll o.fuel st with
    | [] => none' search
    | results => found (results.map shown)
  else
    match prog.runFast o.fuel arr with
    | some r => found [shown (toFun r)]
    | none => none' "the program has none, the fuel ran out, or the \
        branch the deterministic interpreter chose failed (try --all)"

/-- The report on a run, with what `--check` says of it. The program is run again
with the tests in it, which stops where the first run stopped for want of fuel. -/
def addCheck (o : Options) (names : List String) (st : St) (prog : Program) (ts : Toks)
    (r : Report) : Report :=
  if !o.check || r.code != 0 then r else
  let (tests, bad) := specTests prog ((chansOf [] ts).map (·.1)) ts
  let notes := bad.map fun (w, why) => s!"interp: --check cannot test '{w}': {why}"
  if tests.isEmpty then
    { r with err := r.err ++ notes ++ ["interp: --check found no specification to test"], code := 1 }
  else
    let checked := prog.checked tests o.fuel
    -- the names of the command line's values may come after the program's own
    let names := checked.names ++ names.drop checked.names.length
    match (finalStates { o with fuel := checkedFuel o.fuel } names st checked).findSome? (unmetIn prog tests) with
    | some why => { r with err := r.err ++ notes ++ [s!"interp: {why}"], code := 4 }
    | none => { r with
        out := r.out ++ ["check: no call in this run breaks its specification"]
        err := r.err ++ notes }

/-- Why `--trace` cannot run a program with the other options, if it cannot. -/
def traceConflict (o : Options) (setNames : List String) (ts : Toks) : Option String :=
  if !o.trace then none
  else if o.all || o.dist || o.net || o.b4 || o.b4Code then
    some "--trace follows one run, so it cannot be combined with --all, --dist, --net, --b4 or --b4-code"
  else if isNet (chansOf setNames ts) ts then
    some "--trace does not run a network of processes"
  else none

/-- Run a program and print what it reaches. -/
def runProgram (o : Options) (names : List String) (st : St) (prog : Program) (ts : Toks)
    (clash : Option String) (actions : List Action) : IO UInt32 := do
  let r := addCheck o names st prog ts (report o names st prog clash actions)
  r.out.forM IO.println
  r.err.forM IO.eprintln
  return r.code

/-- The report on a source text, as `main` makes it for a program that is not a network. -/
def reportSource (o : Options) (src : String) : Except String Report := do
  let setNames := (o.sets.map (·.1)).foldl (fun ns w => (intern w ns).2) []
  let ts ← readToks src
  if let some e := traceConflict o setNames ts then throw e
  let prog ← parseToksWith setNames ts
  let (names, st) ← initialState prog.names o.sets
  return addCheck o names st prog ts
    (report o names st prog (findClash o setNames ts) (← actionsOf setNames ts))

/-- Programs with a clash in some branches, or in all, and what each mode prints. -/
def clashTests : List (String × Options × String × Report) :=
  let two := "(A 0:= 1 or A 1:= 1) || A 0:= 2"
  let sets := [("A", "[0;0]")]
  let note := ["interp: note: a branch has no poststate, because both processes of a || assign A 0"]
  let clash : Report := ⟨[], ["interp: both processes of a || assign A 0"], 2⟩
  let lost := fun p => s!"{p}: no final state (no termination within the fuel, or a failed ensure, or a clash)"
  let half := "if 1/2 then A 0:= 1 else A 1:= 1 fi || A 0:= 2"
  [("clash, --all", { all := true, sets }, two, ⟨["A = [2; 1]"], note, 0⟩),
   ("clash, --timed --all", { all := true, timed := true, sets }, two, ⟨["A = [2; 1], time = 0"], note, 0⟩),
   ("clash, --dist", { dist := true, sets }, half, ⟨["1/2: A = [2; 1]", lost "1/2"], note, 0⟩),
   ("clash, once", { sets }, two, clash),
   ("clash, --timed", { timed := true, sets }, two, clash),
   ("clash in all, --all", { all := true, sets }, "A 0:= 1 || A 0:= 2", clash),
   ("clash in all, --dist", { dist := true, sets }, "A 0:= 1 || A 0:= 2", ⟨[lost "1"], note, 2⟩),
   ("clash, bad options", { dist := true, all := true, sets }, two,
     ⟨[], ["interp: --dist cannot be combined with --timed or --all"], 1⟩),
   ("no clash, --all", { all := true, sets }, "(A 0:= 1 or A 0:= 3) || A 1:= 2",
     ⟨["A = [1; 2]", "A = [3; 2]"], [], 0⟩),
   -- One final state is one outcome, whatever items the branches assigned on the way.
   ("same state, --dist", { dist := true, sets := [("A", "[1;1;0]")] },
     "if 1/2 then A 0:= 1 else A 1:= 1 fi || A 2:= 2", ⟨["1: A = [1; 1; 2]"], [], 0⟩),
   ("no || in one branch, --dist", { dist := true, sets := [("A", "[1;1]")] },
     "if 1/2 then ok else (A 0:= 1 || A 1:= 1) fi", ⟨["1: A = [1; 1]"], [], 0⟩)]

/-- What `--check` prints, and its exit status, in each mode. -/
def checkTests : List (String × Options × String × Report) :=
  let fine := "check: no call in this run breaks its specification"
  let wrong := "interp: a call of 'x′ = 1' does not satisfy it: x′ = 2"
  let either := "x′ = 1 ⇐ x:= 1 or x:= 2"
  let deep := "x′ > x ⇐ x:= x+1. if x < 50 then x′ > x else ok fi"
  [("check", { check := true }, "x′ = 1 ⇐ x:= 1", ⟨["x = 1", fine], [], 0⟩),
   ("check, wrong", { check := true }, "x′ = 1 ⇐ x:= 2", ⟨["x = 2"], [wrong], 4⟩),
   ("check, --timed", { check := true, timed := true }, "x′ = 1 ⇐ x:= 2. tick",
     ⟨["x = 2, time = 1"], [wrong], 4⟩),
   ("check, the branch taken", { check := true }, either, ⟨["x = 1", fine], [], 0⟩),
   ("check, --all", { check := true, all := true }, either, ⟨["x = 1", "x = 2"], [wrong], 4⟩),
   ("check, --timed --all", { check := true, all := true, timed := true }, either,
     ⟨["x = 1, time = 0", "x = 2, time = 0"], [wrong], 4⟩),
   ("check, --dist", { check := true, dist := true }, "x′ = 1 ⇐ if 1/2 then x:= 1 else x:= 2 fi",
     ⟨["1/2: x = 1", "1/2: x = 2"], [wrong], 4⟩),
   -- 151 is the least fuel this run takes: the tests must not run out of it.
   ("check, least fuel", { check := true, fuel := 151 }, deep, ⟨["x = 50", fine], [], 0⟩),
   -- and a branch that the fuel leaves out is not tested.
   ("check, a branch out of reach", { check := true, all := true, fuel := 5 },
     "x′ = 1 ⇐ x:= 1 or (tick. tick. tick. tick. x:= 2)", ⟨["x = 1", fine], [], 0⟩),
   ("check, a branch in reach", { check := true, all := true, fuel := 7 },
     "x′ = 1 ⇐ x:= 1 or (tick. tick. tick. tick. x:= 2)", ⟨["x = 1", "x = 2"], [wrong], 4⟩),
   ("no check", {}, "x′ = 1 ⇐ x:= 2", ⟨["x = 2"], [], 0⟩),
   ("check, no poststate", { check := true }, "x′ = 1 ⇐ ensure ⊥", ⟨[], ["interp: no poststate — \
     the program has none, the fuel ran out, or the branch the deterministic interpreter chose \
     failed (try --all)"], 2⟩),
   ("check, nothing to test", { check := true }, "x:= 1",
     ⟨["x = 1"], ["interp: --check found no specification to test"], 1⟩),
   ("check, one that cannot be tested", { check := true },
     "x′ = 1 ⇐ x:= 1. x′ = w\nx′ = w ⇐ ok",
     ⟨["x = 1", fine], ["interp: --check cannot test 'x′ = w': the program has no variable 'w'"], 0⟩)]

/-- Programs with rationals, and what each mode prints. -/
def ratTests : List (String × Options × String × Report) :=
  let line := fun out => (⟨[out], [], 0⟩ : Report)
  [("a third", {}, "x:= 1/3", line "x = 1/3"),
   ("rationals", {}, "x:= 7 / 2. y:= x * 1.5. z:= x + 0.5. w:= [x; -x]",
     line "x = 7/2, y = 21/4, z = 4, w = [7/2; -7/2]"),
   ("a rational input", { sets := [("x", "1/3")] }, "b:= x + x + x = 1", line "x = 1/3, b = ⊤"),
   ("rationals, --timed", { timed := true }, "x:= 0.1 + 0.2. tick", line "x = 3/10, time = 1"),
   ("rationals, --all", { all := true }, "x:= 1/2 or x:= 2/3 or x:= 2/2",
     ⟨["x = 1/2", "x = 2/3", "x = 1"], [], 0⟩),
   ("rationals, --dist", { dist := true }, "if 1/3 then x:= 1/2 else x:= 0.5 fi", line "1: x = 1/2"),
    ("rationals, --check", { check := true }, "x′ = 1/3 ⇐ x:= 1/3",
      ⟨["x = 1/3", "check: no call in this run breaks its specification"], [], 0⟩),
    ("rationals, --check, wrong", { check := true }, "x′ = 1/3 ⇐ x:= 0.3",
      ⟨["x = 3/10"], ["interp: a call of 'x′ = 1 / 3' does not satisfy it: x′ = 3/10"], 4⟩)]

/-- Programs with open actions, and what each prints, or the error it gives. -/
def openTests : List (String × Options × String × Except String Report) :=
  let t : Options := { trace := true, timed := true }
  let sticks := [("chopstick", "[⊥;⊥;⊥;⊥;⊥]")]
  let none' := "[⊥; ⊥; ⊥; ⊥; ⊥]"
  let ok : List String → Except String Report := fun out => .ok ⟨out, [], 0⟩
  let note := "interp: note: the run does no open action, so there is no trace"
  let combined := "--trace follows one run, so it cannot be combined with --all, --dist, --net, --b4 or --b4-code"
  [("one philosopher", { t with sets := sticks }, Lang.Demo.openDiningSrc ++ "P(0)",
     ok ["0: think(0)", "3: eat(0) uses chopstick 0 = ⊤, chopstick 1 = ⊤",
       s!"chopstick = {none'}, i = 0, time = 6"]),
   ("two philosophers, one after the other", { t with sets := sticks }, Lang.Demo.openDiningSrc ++ "P(4). P(1)",
     ok ["0: think(4)", "3: eat(4) uses chopstick 4 = ⊤, chopstick 0 = ⊤",
       "6: think(1)", "9: eat(1) uses chopstick 1 = ⊤, chopstick 2 = ⊤",
       s!"chopstick = {none'}, i = 0, time = 12"]),
   ("two philosophers at once", { t with sets := sticks }, Lang.Demo.openDiningSrc ++ "P(0) || P(2)",
     ok ["0: think(0)", "0: think(2)", "3: eat(0) uses chopstick 0 = ⊤, chopstick 1 = ⊤",
       "3: eat(2) uses chopstick 2 = ⊤, chopstick 3 = ⊤", s!"chopstick = {none'}, i = 0, time = 6"]),
   ("⊕, and a call P i", { t with sets := sticks },
     "⊕ mod 5. eat(i) ⇐ open uses (chopstick i, chopstick(i⊕1)). tick  chopstick 0:= ⊤. eat 4",
     ok ["0: eat(4) uses chopstick 4 = ⊥, chopstick 0 = ⊤", "chopstick = [⊤; ⊥; ⊥; ⊥; ⊥], i = 0, time = 1"]),
   ("a point before the next refinement", t, "a ⇐ open. tick. tick. b ⇐ open. tick  (a. a) || (tick. b. b)",
     ok ["0: a", "1: b", "2: a", "2: b", ", time = 4"]),
   ("processes merged by time", t, "a ⇐ open. tick. tick  b ⇐ open. tick  (a. a) || (tick. b. b)",
     ok ["0: a", "1: b", "2: a", "2: b", ", time = 4"]),
   ("without --trace", { sets := sticks }, Lang.Demo.openDiningSrc ++ "P(0)", ok [s!"chopstick = {none'}, i = 0"]),
   ("--all", { all := true }, "a ⇐ open assigns (y)  y:= 1 or y:= 2. a", ok ["y = 1", "y = 2"]),
   ("--dist", { dist := true }, "a ⇐ open assigns (y)  if 1/2 then a else y:= 1 fi",
     ok ["1/2: y = 0", "1/2: y = 1"]),
   -- An action assigns nothing in a run, but its variables are its process's.
   ("assigns", { t with sets := [("x", "3"), ("A", "[5;6]")] },
     "w(i) ⇐ open uses (x) assigns (y, A i) uses (A (0-i))  w(1)",
     ok ["0: w(1) uses x = 3, A (-1) = 0 assigns y, A 1", "x = 3, A = [5; 6], i = 0, y = 0, time = 0"]),
   ("both assign", t, "a ⇐ open assigns (y)  b ⇐ open assigns (y)  a || b",
     .error "both processes of a || assign y"),
   ("action and assignment", t, "a ⇐ open assigns (y)  a || y:= 1",
     .error "both processes of a || assign y"),
   ("one uses, one assigns", t, "a ⇐ open uses (y)  a || y:= 1",
     ok ["0: a uses y = 0", "y = 1, time = 0"]),
   ("different items", { t with sets := [("A", "[1;2]")] }, "a(i) ⇐ open assigns (A i)  a(0) || a(1)",
     ok ["0: a(0) assigns A 0", "0: a(1) assigns A 1", "A = [1; 2], i = 0, time = 0"]),
   ("item kept beside an assignment", { t with sets := [("A", "[1;2]")] },
     "a(i) ⇐ open assigns (A i)  a(0) || A 1:= 7",
     ok ["0: a(0) assigns A 0", "A = [1; 7], i = 0, time = 0"]),
   ("same item", { t with sets := [("A", "[1;2]")] }, "a(i) ⇐ open assigns (A i)  a(1) || a(1)",
     .ok ⟨[], ["interp: both processes of a || assign A 1"], 2⟩),
   ("its parameter", t, "a(i) ⇐ open assigns (i)  a(1)", .error "'a' may not assign its parameter 'i'"),
   ("no main program", t, "a ⇐ open", ok ["0: a", ", time = 0"]),
   ("a main program in parentheses", t, "a ⇐ open. tick  b ⇐ open  (a. b) || b",
     ok ["0: a", "0: b", "1: b", ", time = 1"]),
   ("open with an index in parentheses", { sets := [("i", "1")] },
     "open:= [1;2]. P. y:= open 1  P ⇐ open (i):= 3", ok ["i = 1, open = [1; 3], y = 3"]),
   ("open with only an index in parentheses", {}, "P ⇐ open (i):= 3  P", ok ["open = 0, i = 0"]),
   ("defined twice", t, "a ⇐ open  a ⇐ ok  a", .error "'a' is defined twice"),
   ("in a loop", t, "a ⇐ open uses (n). tick  while n < 2 do a. n:= n+1 od",
     ok ["0: a uses n = 0", "1: a uses n = 1", "n = 2, time = 2"]),
   -- What comes after `∞` never happens, and a run without a poststate has no trace.
   ("after ∞", t, "a ⇐ open  a. assert false. a", ok ["0: a", ", time = ∞"]),
   ("no poststate", t, "a ⇐ open  a. ensure false", .ok ⟨[], ["interp: no poststate — the program has \
     none (a failed `ensure`), the fuel ran out, or the branch the deterministic interpreter chose \
     failed (try --timed --all)"], 2⟩),
   ("no action", t, "x:= 1", .ok ⟨["x = 1, time = 0"], [note], 0⟩),
   -- `open`, `uses` and `assigns` stay names.
   ("open as a variable", {}, "open:= 2. uses:= open. assigns:= uses + open",
     ok ["open = 2, uses = 2, assigns = 4"]),
   ("open as an array", { sets := [("open", "[1;2]")] }, "P ⇐ open 0:= 3  P", ok ["open = [3; 2]"]),
   ("open as a specification", {}, "P ⇐ open. x:= x+1  open ⇐ x:= 1  P", ok ["x = 2"]),
   -- On one line `open` with an index and `:=` is an array, whatever the index is.
   ("open with a name as an index", {}, "P ⇐ open i:= 3  P", ok ["open = 0, i = 0"]),
   ("open with a number as an index", {}, "P ⇐ open 0:= 3  P", ok ["open = 0"]),
   ("open with two indices", {}, "P ⇐ open i 0:= 3  P", ok ["open = 0, i = 0"]),
   ("open with an if as an index", {}, "P ⇐ open (if i=0 then 1 else 0 fi):= 3  P", ok ["open = 0, i = 0"]),
   -- The next line begins the main program, unless `open` is a name elsewhere.
   ("an assignment on the next line", t, "P ⇐ open\ni:= 3. P", ok ["0: P", "i = 3, time = 0"]),
   ("an item assigned on the next line", { t with sets := [("A", "[1;2]")] }, "P ⇐ open -- think\n\nA 1:= 3. P",
     ok ["0: P", "A = [1; 3], time = 0"]),
   ("uses on the next line", t, "P ⇐ open\n  uses (i)\ni:= 3. P", ok ["0: P uses i = 3", "i = 3, time = 0"]),
   ("an index on the next line", { sets := [("open", "[1;2]")] }, "P ⇐ open\n  0:= 3\nP", ok ["open = [3; 2]"]),
   ("open as both", {}, "P ⇐ open. open:= 1  P", .error "'P ⇐ open' leaves a specification open \
     only when the program does not use 'open' as a name"),
   ("uses as a specification", t, "a ⇐ open  uses(k) ⇐ x:= k  uses(3)",
     .ok ⟨["k = 0, x = 3, time = 0"], [note], 0⟩),
   ("no parentheses", t, "a ⇐ open uses x  a", .error "after 'open', 'uses' needs its variables in \
     parentheses: uses (x, y)"),
   ("nothing in the parentheses", t, "a ⇐ open uses ()  a", .error "expected a name, found ')'"),
   ("not a variable", t, "a ⇐ open uses (x+1)  a", .error "expected ')', found '+'"),
   ("a specification's text", t, "x′ = 1 ⇐ open", .error "'x′ = 1' says what it does: only a name can be left open"),
   ("--trace --check", { t with check := true }, "x′ = 1 ⇐ a. x:= 1\na ⇐ open uses (x). tick",
     ok ["0: a uses x = 0", "x = 1, time = 1", "check: no call in this run breaks its specification"]),
   ("--trace --all", { t with all := true }, "a ⇐ open  a", .error combined),
   ("--trace --dist", { t with dist := true }, "a ⇐ open  a", .error combined),
   ("--trace --net", { t with net := true }, "a ⇐ open  a", .error combined),
   ("--trace --b4", { t with b4 := true }, "a ⇐ open  a", .error combined),
   ("--trace, a network", t, "a ⇐ open  (c! 1. a) || (c?)",
     .error "--trace does not run a network of processes")]

/-- Check that the tokenizer takes each demonstration source to the token list
the parser theorems are stated of. Those theorems (`parseToks_sumTo` and its
fellows) prove that the parser turns those tokens into the Lean programs, so
passing here means the binary runs exactly what the library proves about. -/
def runSelfTest : IO UInt32 := do
  let mut bad : Nat := 0
  for (name, src, toks) in Lang.Demo.selfTests ++ Lang.Demo.netSelfTests do
    match readToks src with
    | .ok ts =>
      if ts == toks then
        IO.println s!"ok    {name}: tokenizes to the token list of the parser theorem"
      else
        IO.eprintln s!"FAIL  {name}: tokens differ from the proved list"
        bad := bad + 1
    | .error e =>
      IO.eprintln s!"FAIL  {name}: {e}"
      bad := bad + 1
  -- `=`, `≠` and `mod` after `y:= y/2`, which is an integer for an even `y`, also when
  -- numbers are b4's. `e` and `o` are what `even y` and `odd y` mean. `Float32` runs only
  -- here: the kernel proves the same rules on the bits (`Demo.eq_real`, `Demo.mod_real`).
  let halfSrc := "y:= y/2. b:= y = 5. n:= y ≠ 5. e:= y mod 2 = 0. o:= y mod 2 = 1. l:= [y] = [5]"
  let halfTests : List (Int × List Bool) :=
    [(10, [true, false, false, true, true]), (12, [false, true, true, false, false]),
     (-10, [false, true, false, true, false]), (0, [false, true, true, false, false])]
  for (float, y, want) in [false, true].flatMap fun f => halfTests.map (f, ·) do
    let kind := if float then "single-precision" else "exact"
    let got := do
      let prog ← parseToksWith ["y"] (← tokenize (halfSrc.length + 1) halfSrc.toList) float
      let some r := prog.runFast 1000 (Array.ofFn (n := prog.names.length) fun i =>
        if i.1 == 0 then Value.int y else .int 0) | throw "no poststate"
      return ["b", "n", "e", "o", "l"].map fun w => (prog.names.idxOf? w).map (toFun r)
    match got with
    | .ok vs =>
      if vs == want.map (some <| .bool ·) then
        IO.println s!"ok    half of {y}, {kind}: =, ≠ and mod are right on a whole number"
      else IO.eprintln s!"FAIL  half of {y}, {kind}: b, n, e, o, l = {reprStr vs}"; bad := bad + 1
    | .error e => IO.eprintln s!"FAIL  half of {y}, {kind}: {e}"; bad := bad + 1
  -- The b4 compiler against the interpreters, on the demonstrations it takes.
  let given : List (ℕ × ℤ) → St := fun l x => .int (((l.lookup x).getD 0))
  let b4Tests : List (String × List String × Toks × St) :=
    [("sumTo", ["n"], Lang.Demo.sumToToks, given [(0, 10)]),
     ("exitLoop", ["n", "x"], Lang.Demo.exitLoopToks, given [(0, 5)]),
     ("deepExit", [], Lang.Demo.deepExitToks, given []),
     ("forLoop", ["n"], Lang.Demo.forLoopToks, given [(0, 10)]),
     ("gcd", ["x", "y"], Lang.Demo.gcdToks, given [(0, 12), (1, 18)]),
     ("swap", ["x", "y"], Lang.Demo.swapToks, given [(0, 1), (1, 2)]),
     ("fastExp", ["x", "y"], Lang.Demo.fastExpToks, given [(0, 2), (1, 13)]),
     ("parity", ["y"], Lang.Demo.parityToks, given [(0, 7)]),
     ("specs", ["x", "y"], Lang.Demo.specsToks, given [(0, 3), (1, 4)]),
     ("dining", [], Lang.Demo.diningToks, given []),
     ("sort", ["n", "A"], Lang.Demo.sortToks, Function.update (given [(0, 6)]) 1
       (.list ([5, 3, 9, 1, 4, 2].map .int)))]
  -- The allocator: read from its source, it is the statement proved (Alloc.alloc_sEval).
  let allocToks := (tokenize (Aptop.ProgramTheory.Alloc.allocSrc.length + 1) Aptop.ProgramTheory.Alloc.allocSrc.toList).toOption.getD []
  match parseB4 ["n", "M"] allocToks with
  | .ok bp =>
    if reprStr bp.procs == reprStr [Aptop.ProgramTheory.Alloc.allocStmt] then
      IO.println "ok    alloc: the source reads as the allocator proved in Alloc"
    else IO.eprintln "FAIL  alloc: the source does not read as the proved allocator"; bad := bad + 1
  | .error e => IO.eprintln s!"FAIL  alloc: {e}"; bad := bad + 1
  -- The operators the compiler takes by rewriting or with relative hops.
  let opsSrc := "a:= 0-7. b:= 2. q:= a div b. r:= a mod b. q2:= a div (0-b). r2:= a mod (0-b). \
    q3:= 7 div (0-2). y:= a^3. z:= a^0. w:= if a > 2 then a*10 else A (b-1) fi. \
    p:= a < b. f:= ¬p. c:= p ∧ f. d:= p ∨ f. e:= p ⇒ f. g:= f <- p. h:= p == f. k:= (p = f) = c"
  let opsToks := (tokenize (opsSrc.length + 1) opsSrc.toList).toOption.getD []
  let b4Tests := b4Tests ++
    [("operators", ["A"], opsToks, Function.update (given []) 0 (.list ([4, 5, 6].map .int)))]
  -- Reals, on b4's float instructions.
  let realsSrc := "x:= 1.5. y:= x * 2 - 0.25. z:= y / 4. b:= z < 1. c:= z ≥ 0.6875. n:= 7 / 2. \
    w:= -x. k:= 3. r:= k + w. A 0:= A 1 * x"
  let realsToks := (tokenize (realsSrc.length + 1) realsSrc.toList).toOption.getD []
  let b4Tests := b4Tests ++
    [("reals", ["A"], realsToks, Function.update (given []) 0 (.list [.real 0, .real 0x40000000]))]
  -- Whole lists: literals, copies, `#`, and two-dimensional arrays by rows.
  let srcToks := fun (src : String) => (tokenize (src.length + 1) src.toList).toOption.getD []
  let b4Tests := b4Tests ++
    [-- Names that are also registers, addresses or labels in the listing.
     ("names", [], srcToks "P ⇐ if A < 3 then A:= A+1. L1:= L1 + main. P else BAD:= L1 fi A:= 0. main:= 5. _P:= 1. P",
       given []),
     ("arrays", [], Lang.Demo.arraysToks, given []),
     ("open action", ["A"], srcToks "a(i) ⇐ open uses (x) assigns (y, A i). x:= x+1. tick  y:= 4. a(1). a(0)",
       Function.update (given []) 0 (.list ([7, 8].map .int))),
     ("listSum", ["L"], Lang.Demo.listSumToks, Function.update (given []) 0 (.list ([3, 4, 5].map .int))),
     ("lists", [], srcToks "A:= [1;2;3]. B:= [0;0;0]. B:= A. B 0:= 9. A:= [A 2; A 1; A 0]. n:= #A",
       given []),
     ("2-D arrays", [], srcToks "A:= [[1;2;3];[4;5;6]]. A 1 2:= 9. i:= 0. s:= 0. \
       while i < #A do j:= 0. while j < #(A i) do s:= s + A i j. j:= j+1 od. i:= i+1 od", given []),
     ("2-D input", ["M"], srcToks "M 0 1:= M 1 0 + M 1 1", Function.update (given []) 0
       (.list [.list ([1, 2].map .int), .list ([3, 4].map .int)]))]
  let heap : List ℤ → St := fun ms => Function.update (given [(0, 5)]) 1 (.list (ms.map .int))
  let b4Tests := b4Tests ++
    [("alloc (split)", ["n", "M"], allocToks, heap ([-1, 17] ++ List.replicate 18 0)),
     ("alloc (merge)", ["n", "M"], allocToks,
       Function.update (heap [6, 3, 0, 0, 0, 0, 11, 2, 0, 0, 0, -1, 6, 1, 0, 0, 0, 0, 0, 0]) 0 (.int 7)),
     ("alloc (none)", ["n", "M"], allocToks,
       Function.update (heap [6, 3, 1, 0, 0, 0, -1, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0]) 0 (.int 2))]
  -- Backtracking on b4 against the interpreter's search: the first poststate, or none.
  let subsetStart : ℤ → St := fun t =>
    Function.update (Function.update (given [(0, 6), (1, t)]) 2 (.list ([3, 34, 4, 12, 5, 2].map .int)))
      3 (.list (List.replicate 6 (.int 0)))
  let btTests : List (String × List String × Toks × St) :=
    [("backtrack", [], Lang.Demo.backtrackToks, given []),
     ("subset (19)", ["n", "t", "A", "X"], Lang.Demo.subsetToks, subsetStart 19),
     ("subset (none)", ["n", "t", "A", "X"], Lang.Demo.subsetToks, subsetStart 100)]
  for (name, names, toks, start) in btTests do
    match parseToksWith names toks true, b4Outcome names toks start 100000 with
    | .ok prog, .ok b =>
      let ok := match b.status, prog.runAll 1000 start with
        | .failed, [] => true
        | .halted, r :: _ => b.agreesWith prog.names r
        | _, _ => false
      if ok then IO.println s!"ok    {name}: b4 backtracks to what the interpreter's search finds"
      else IO.eprintln s!"FAIL  {name}: b4 and the interpreter's search differ"; bad := bad + 1
    | .error e, _ | _, .error e => IO.eprintln s!"FAIL  {name}: {e}"; bad := bad + 1
  -- A search that keeps more choice points than fit: the machine says so.
  let fullSrc := "i:= 0. while i < 70 do (x:= 0 or x:= 1). i:= i+1 od. ensure false"
  match b4Outcome [] ((tokenize (fullSrc.length + 1) fullSrc.toList).toOption.getD []) (given []) 100000 with
  | .ok b =>
    if b.status == .full then IO.println "ok    full: b4 says when there is no room for a choice point"
    else IO.eprintln "FAIL  full: b4 did not report running out of choice points"; bad := bad + 1
  | .error e => IO.eprintln s!"FAIL  full: {e}"; bad := bad + 1
  -- An index outside its array: the check before it stops the machine.
  let faultSrc := "A:= [1; 2; 3]. i:= 0. while i < 5 do A i:= i. i:= i+1 od"
  match b4Outcome [] ((tokenize (faultSrc.length + 1) faultSrc.toList).toOption.getD []) (given []) 100000 with
  | .ok b =>
    if b.status == .fault then IO.println "ok    fault: b4 stops when an index leaves its array"
    else IO.eprintln "FAIL  fault: b4 did not stop at an index outside its array"; bad := bad + 1
  | .error e => IO.eprintln s!"FAIL  fault: {e}"; bad := bad + 1
  -- Probabilistic choice on b4: with any seed, an outcome the program may have.
  let probTests : List (String × Toks) :=
    [("probEx1", Lang.Demo.probEx1Toks), ("probEx2", Lang.Demo.probEx2Toks),
     ("rand", Lang.Demo.randToks)]
  for (name, toks) in probTests do
    match parseToksWith [] toks with
    | .ok prog =>
      let outcomes := prog.runAll 1000 (given [])
      let runs := (List.range 40).map fun i => b4Outcome [] toks (given []) 100000 (i * 7919 + 1)
      let seen := runs.filterMap fun r => r.toOption
      if seen.length == runs.length && seen.all (fun b => outcomes.any (b.agreesWith prog.names ·)) then
        let kinds := (seen.map (·.vars)).eraseDups.length
        IO.println s!"ok    {name}: b4 gives outcomes the program may have ({kinds} of them in 40 seeds)"
      else IO.eprintln s!"FAIL  {name}: b4 gave an outcome the program cannot have"; bad := bad + 1
    | .error e => IO.eprintln s!"FAIL  {name}: {e}"; bad := bad + 1
  -- The listing of each one's code: it assembles to the compiler's bytes again.
  for (name, names, toks, start) in b4Tests do
    match (do B4Listing.ofToks names toks (← parseB4 names toks) start) with
    | .ok ls => IO.println s!"ok    {name}: the listing of its b4 code assembles to it \
        ({(ls.map (·.2)).sum} bytes)"
    | .error e => IO.eprintln s!"FAIL  {name}: b4 listing: {e}"; bad := bad + 1
  for (name, names, toks, start) in b4Tests do
    match parseToksWith names toks true, b4Outcome names toks start 100000 with
    | .ok prog, .ok b =>
      let arr : Array Value := Array.ofFn (n := prog.names.length) fun i => start i.1
      match prog.runFast 100000 arr with
      | some r =>
        if b.agreesWith prog.names (toFun r) then
          IO.println s!"ok    {name}: b4 computes what the interpreter does"
        else IO.eprintln s!"FAIL  {name}: b4 and the interpreter differ"; bad := bad + 1
      | none => IO.eprintln s!"FAIL  {name}: the interpreter found no poststate"; bad := bad + 1
    | .error e, _ | _, .error e => IO.eprintln s!"FAIL  {name}: {e}"; bad := bad + 1
  for (name, _, toks) in Lang.Demo.netSelfTests do
    let start : St := if name == "doubler" then Function.update init 0 (.list [.int 1, .int 2, .int 5]) else init
    if name == "doubler" || name == "netItems" then continue
    match netOutcome false [] toks start 1000 1000 true, b4Outcome [] toks start 10000 with
    | .ok o, .ok b =>
      if b.agrees o then IO.println s!"ok    {name}: the b4 swarm computes what the network machine does"
      else IO.eprintln s!"FAIL  {name}: the b4 swarm and the network machine differ"; bad := bad + 1
    | _, _ => IO.eprintln s!"FAIL  {name}: does not run on both"; bad := bad + 1
  for t in Lang.Demo.networkItemTests do
    let name := t.1
    if Lang.Demo.networkItemsAre t then IO.println s!"ok    {name}: the network machine and b4 give what they must"
    else IO.eprintln s!"FAIL  {name}: the network machine or b4 gives something else"; bad := bad + 1
  for (name, o, src, want) in clashTests ++ checkTests ++ ratTests do
    match reportSource o src with
    | .ok got =>
      if got == want then IO.println s!"ok    {name}: prints what it must"
      else IO.eprintln s!"FAIL  {name}: prints {got.out} {got.err} ({got.code})"; bad := bad + 1
    | .error e => IO.eprintln s!"FAIL  {name}: {e}"; bad := bad + 1
  for (name, o, src, want) in openTests do
    let shown : Except String Report → String
      | .ok r => s!"{r.out} {r.err} ({r.code})"
      | .error e => s!"error: {e}"
    let got := reportSource o src
    if shown got == shown want then IO.println s!"ok    open action, {name}: prints what it must"
    else IO.eprintln s!"FAIL  open action, {name}: {shown got}, not {shown want}"; bad := bad + 1
  if bad == 0 then
    IO.println "all self-tests passed"
    return 0
  else
    return 3

/-- Run a network and print what it does. -/
def runNetwork (o : Options) (setNames : List String) (ts : Toks) : IO UInt32 := do
  let parsed := do
    let (prog, shared) ← parseNetwork true setNames ts
    let (names, st) ← initialState prog.names o.sets
    let np ← toNet prog (chansOf setNames ts) st shared
    return (prog, names, st, np)
  match parsed with
  | .error e =>
    IO.eprintln s!"interp: {e}"
    return 1
  | .ok (prog, _, st, np) =>
    let (c, status) := np.run prog o.fuel o.fuel st
    if let some i := np.clash prog c then
      IO.eprintln s!"interp: both processes of a || assign {i}"
      return 2
    let out := np.outcome prog o.fuel o.fuel st
    let vars := ", ".intercalate (out.vars.map fun (w, v) => s!"{w} = {v.render}")
    let time := match status with
      | .deadlock => "∞"
      | _ => renderTime (finishTime c)
    IO.println (if vars.isEmpty then s!"time = {time}" else s!"{vars}, time = {time}")
    for (w, sc) in out.scripts do
      let vs := "; ".intercalate (sc.map fun (v, _) => v.render)
      let ts := "; ".intercalate (sc.map fun (_, t) => renderTime t)
      IO.println s!"{w} = [{vs}] sent at [{ts}]"
    match status with
    | .done => return 0
    | .deadlock =>
      let waiting := (c.ps.zipIdx.filter fun (pc, _) => !pc.k.isEmpty).map fun (pc, i) =>
        match pc.k with
        | .recv ch _ :: _ =>
          s!"process {i + 1} waits for input on {(np.chans[ch]?.map (·.1)).getD "?"}"
        | _ => s!"process {i + 1} cannot go on"
      IO.println s!"deadlock: {", ".intercalate waiting}; that input never comes"
      return 0
    | .running =>
      IO.eprintln s!"interp: the processes were still running after {o.fuel} rounds \
        (--fuel); shown is what they had done"
      return 2

/-- Compile to b4 and print the code. -/
def listB4 (o : Options) (setNames : List String) (ts : Toks) : IO UInt32 := do
  let listed := do
    let bp ← parseB4 setNames ts
    let (names, st) ← initialState bp.names o.sets true
    B4Listing.ofToks setNames ts { bp with names := names } st
  match listed with
  | .error e =>
    IO.eprintln s!"interp --b4-code: {e}"
    return 1
  | .ok ls =>
    for ((text, size), k) in ls.zipIdx do
      IO.println s!"# {if ls.length == 1 then "" else s!"process {k + 1}: "}{size} bytes"
      IO.print text
    return 0

/-- Compile to b4, run, and print what the machines hold. -/
def runB4 (o : Options) (setNames : List String) (ts : Toks) : IO UInt32 := do
  let parsed := do
    let bp ← parseB4 setNames ts
    let (names, st) ← initialState bp.names o.sets true
    let bp := { bp with names := names }
    return (bp, st)
  let seed ← match o.seed with
    | some k => pure k
    | none => pure ((← IO.monoNanosNow) % 2147483646)
  let parsed := do
    let (bp, st) ← parsed
    let out ← bp.run st o.fuel seed
    return (bp, st, out)
  match parsed with
  | .error e =>
    IO.eprintln s!"interp --b4: {e}"
    return 1
  | .ok (bp, st, out) =>
    -- The theorems hold while no value leaves 32 bits: check against the
    -- language's own interpreters, and say so if the machine went outside.
    let agrees : Bool :=
      if out.status == .running || out.status == .fault then true
      else if bp.procs.length == 1 && bp.chans.isEmpty then
        match parseToksMode false setNames ts true with
        | .ok prog =>
          if bp.names.contains "#seed" then
            -- a probabilistic choice: one of the outcomes the program may have
            (prog.runAll o.fuel st).any (out.agreesWith prog.names ·)
          else if (bp.procs ++ bp.defs.map (·.2)).any (·.backtracks) then
            -- backtracking finds the first poststate of the search
            match out.status, prog.runAll o.fuel st with
            | .failed, [] => true
            | .full, _ => true
            | .halted, r :: _ => out.agreesWith prog.names r
            | _, _ => false
          else
          let arr : Array Value := Array.ofFn (n := prog.names.length) fun i => st i.1
          match prog.runFast o.fuel arr with
          | some r => out.agreesWith prog.names (toFun r)
          | none => true
        | .error _ => true
      else
        match netOutcome true setNames ts st o.fuel o.fuel true with
        | .ok n => n.status == .running || out.status == .running || out.clash.isSome || out.agrees n
        | .error _ => true
    if !agrees then
      IO.eprintln "interp --b4: warning: some value left 32 bits, some index left its array, \
        or = or mod had a real where b4 needs an integer, so the machine's result is not \
        the language's (the compiler is proved correct only within 32 bits and within the arrays)"
    if let some i := out.clash then
      IO.eprintln s!"interp --b4: both processes of a || assign {i}"
      return 2
    if out.status == .full then
      IO.println "no room for more choice points: the search keeps more than b4's memory holds"
      return 2
    if out.status == .failed then
      IO.println "no poststate: every choice ends in an ensure that fails"
      return 2
    if out.status == .fault then
      IO.println "an index left its array: b4 checks every index, and the run stopped there"
      return 2
    let real := fun (v : ℤ) => (Float32.ofBits (B4.fromInt32 v)).toString
    let shown := fun (w : String) (v : ℤ) =>
      if out.reals.contains w then real v else
      match bp.names.idxOf? w with
      | some x => if bp.isBinVar x then (if v == 0 then "⊥" else "⊤") else toString v
      | none => toString v
    let vars := ", ".intercalate (bp.names.filterMap fun w =>
      match out.vars.lookup w, out.arrays.lookup w with
      | some v, _ => some s!"{w} = {shown w v}"
      | none, some l =>
        let item := fun (v : ℤ) => if out.reals.contains w then real v else toString v
        let list := fun (l : List ℤ) => s!"[{"; ".intercalate (l.map item)}]"
        match out.cols.lookup w with
        | some c =>
          if c == 0 then some s!"{w} = []" else
          some s!"{w} = [{"; ".intercalate ((l.toChunks c).map list)}]"
        | none => some s!"{w} = {list l}"
      | none, none => none)
    let time := if out.status == .deadlock then "∞" else toString out.time
    IO.println (if vars.isEmpty then s!"time = {time}" else s!"{vars}, time = {time}")
    for (w, sc) in out.scripts do
      let vs := "; ".intercalate (sc.map fun (v, _) => toString v)
      let tts := "; ".intercalate (sc.map fun (_, t) => toString t)
      IO.println s!"{w} = [{vs}] sent at [{tts}]"
    match out.status with
    | .halted => return 0
    | .deadlock =>
      IO.println "deadlock: the machines that have not halted wait for input that never comes"
      return 0
    | .running =>
      IO.eprintln s!"interp --b4: the machines were still running after {o.fuel} rounds (--fuel)"
      return 2
    | .failed | .full | .fault => return 2

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e =>
    IO.eprintln s!"interp: {e}"
    IO.eprintln usage
    return 1
  | .ok o =>
    if o.help then
      IO.println usage
      return 0
    if o.grammar then
      IO.println grammarText
      return 0
    if o.selftest then
      return (← runSelfTest)
    let src ← match o.demo with
      | some name =>
        match demoSrc name with
        | some src => pure (Except.ok src)
        | none => pure (.error s!"unknown demonstration '{name}' (try sumTo, backtrack, arrays, sort, subset, listSum, exitLoop, deepExit, forLoop, gcd, swap, specs, even, channel, parSwap, seqPar, parTime, probEx1, probEx2, rand, fastExp, dining, sendRecv, buffer, deadlock, doubler or pipeline)")
      | none => readSource o
    let o := match o.demo with
      | some name =>
        { o with sets := (demoDefaults name).filter (fun d => !o.sets.any (·.1 == d.1)) ++ o.sets }
      | none => o
    for (w, _) in o.sets do
      if !validName w then
        IO.eprintln s!"interp: '{w}' cannot be a variable name"
        return 1
    let setNames := (o.sets.map (·.1)).foldl (fun ns w => (intern w ns).2) []
    if (o.b4 || o.b4Code) && o.check then
      IO.eprintln "interp: --check cannot be combined with --b4 or --b4-code"
      return 1
    if o.trace then
      let ts := (src.bind fun text => readToks text).toOption.getD []
      if let some e := traceConflict o setNames ts then
        IO.eprintln s!"interp: {e}"
        return 1
    if o.b4 || o.b4Code then
      match src with
      | .ok text =>
        match readToks text with
        | .ok ts => return (← if o.b4Code then listB4 o setNames ts else runB4 o setNames ts)
        | .error e => IO.eprintln s!"interp: {e}"; return 1
      | .error e => IO.eprintln s!"interp: {e}"; return 1
    if !o.timed && !o.all && !o.dist then
      match src with
      | .ok text =>
        match readToks text with
        | .ok ts =>
          if o.net || isNet (chansOf setNames ts) ts then
            if o.check then
              IO.eprintln "interp: --check does not test a network"
              return 1
            return (← runNetwork o setNames ts)
        | .error _ => pure ()
      | .error _ => pure ()
    let parsed := do
      let src ← src
      let prog ← parseProgramWith setNames src
      let (names, st) ← initialState prog.names o.sets
      let actions ← actionsOf setNames (← readToks src)
      return (prog, names, st, actions)
    match parsed with
    | .error e =>
      IO.eprintln s!"interp: {e}"
      return 1
    | .ok (prog, names, st, actions) =>
      let ts := (src.bind fun text => readToks text).toOption.getD []
      runProgram o names st prog ts (findClash o setNames ts) actions
