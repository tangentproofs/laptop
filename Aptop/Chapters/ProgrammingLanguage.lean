import Verso
import VersoManual
import VersoBlueprint
import Aptop.ProgramTheory.WhileLoop
import Aptop.ProgramTheory.ForLoop
import Aptop.ProgramTheory.Scope
import Aptop.ProgramTheory.Assertions
import Aptop.ProgramTheory.Subprograms
import Aptop.ProgramTheory.ExitLoop
import Aptop.ProgramTheory.TwoDimSearch
import Aptop.ProgramTheory.TimeDependence
import Aptop.ProgramTheory.Arrays
import Aptop.ProgramTheory.GoTo
import Aptop.ProgramTheory.Alias
import Aptop.ProgramTheory.Probabilistic
import Aptop.ProgramTheory.ProbabilisticSums
import Aptop.ProgramTheory.RandomNumbers
import Aptop.ProgramTheory.Blackjack
import Aptop.ProgramTheory.Information
import Aptop.ProgramTheory.Functional
import Aptop.ProgramTheory.Interpreter
import Aptop.ProgramTheory.InterpreterSyntax
import Aptop.ProgramTheory.InterpreterTime
import Aptop.ProgramTheory.InterpreterLangSyntax
import Aptop.ProgramTheory.InterpreterSpec
import Aptop.ProgramTheory.InterpreterTrace
import Aptop.ProgramTheory.InterpreterProb
import Aptop.ProgramTheory.InterpreterFast
import Aptop.ProgramTheory.NetworkLang
import Aptop.ProgramTheory.NetworkBook
import Aptop.ProgramTheory.CompileB4
import Aptop.ProgramTheory.CompileNet
import Aptop.ProgramTheory.CompileNetDeadlock
import Aptop.ProgramTheory.CompileNetCheck
import Aptop.ProgramTheory.CompileFault
import Aptop.ProgramTheory.SourceTexts
import Aptop.ProgramTheory.B4Lang
import Aptop.ProgramTheory.Alloc
import Aptop.ProgramTheory.MM.Examples
import Aptop.ProgramTheory.CompileConverse

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Programming Language" =>

:::group "programming_language_core"
Hehner's Chapter 5: the programming notations of "several languages" —
control structures, scope, data structures, subprograms — explained as
refinement notations or as specifications in the theory of Chapter 4. In book
order: variable declaration and suspension (Section 5.0) are formalized in
`Aptop.ProgramTheory.Scope`; arrays and records (Section 5.1) in
`Aptop.ProgramTheory.Arrays`; the while-loop (Section 5.2.0) in
`Aptop.ProgramTheory.WhileLoop`, the exit-loop (Section 5.2.1) in
`Aptop.ProgramTheory.ExitLoop`, the two-dimensional search (Section 5.2.2) in
`Aptop.ProgramTheory.TwoDimSearch`, the for-loop (Section 5.2.3) in
`Aptop.ProgramTheory.ForLoop`; time and space dependence (Section 5.3) in
`Aptop.ProgramTheory.TimeDependence`; assertions and backtracking
(Section 5.4) in `Aptop.ProgramTheory.Assertions`; the value expression,
functions and procedures (Section 5.5) in `Aptop.ProgramTheory.Subprograms`;
aliasing (Section 5.6) in `Aptop.ProgramTheory.Alias`; probabilistic
programming (Section 5.7) in `Aptop.ProgramTheory.Probabilistic` (its infinite
sums in `Aptop.ProgramTheory.ProbabilisticSums`), random
number generators (Section 5.7.0) in `Aptop.ProgramTheory.RandomNumbers` (with
the blackjack Exercise 344 in `Aptop.ProgramTheory.Blackjack`) and
information (Section 5.7.1) in `Aptop.ProgramTheory.Information`;
and functional programming with function refinement (Sections 5.8 and 5.8.0)
in `Aptop.ProgramTheory.Functional`.
:::

:::definition "data_structures" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Arrays.AS, Aptop.ProgramTheory.Arrays.assignElem, Aptop.ProgramTheory.Arrays.assignA, Aptop.ProgramTheory.Arrays.assignI, Aptop.ProgramTheory.Arrays.assignA_seq, Aptop.ProgramTheory.Arrays.assignI_seq, Aptop.ProgramTheory.Arrays.assignElem_eq_assignA, Aptop.ProgramTheory.Arrays.orElse_arrow_apply, Aptop.ProgramTheory.Arrays.example₁, Aptop.ProgramTheory.Arrays.example₁_naive, Aptop.ProgramTheory.Arrays.example₂, Aptop.ProgramTheory.Arrays.example₂_naive, Aptop.ProgramTheory.Arrays.AS2, Aptop.ProgramTheory.Arrays.assignElem2, Aptop.ProgramTheory.Arrays.assignElem2_eq, Aptop.ProgramTheory.Arrays.Person, Aptop.ProgramTheory.Arrays.RS, Aptop.ProgramTheory.Arrays.assignAge, Aptop.ProgramTheory.Arrays.assignAge_eq")
"In most popular programming languages there is the notion of indexed
variable, usually called an “array” ... Let $`A` be an array name, let $`i` be
any expression of the index type, and let $`e` be any expression of the element
type. Then $`A\,i := e = A'\,i = e \land (\forall j \cdot j \neq i \Rightarrow A'\,j = A\,j) \land x' = x \land y' = y \land \ldots`
This says that after the assignment, element $`i` of $`A` equals $`e`, all other
elements of $`A` are unchanged, and all other variables are unchanged. ... The
Substitution Law $`x := e.\ P = (\text{for } x \text{ substitute } e \text{ in } P)` is very useful,
but unfortunately it does not work for array element assignment. For example,
$`A\,2 := 3.\ i := 2.\ A\,i := 4.\ A\,i = A\,2` should equal $`\top`, because $`i = 2` just before
the final binary expression, and $`A\,2 = A\,2` certainly equals $`\top`. If we try
to apply the Substitution Law, we get ... $`= A\,2 := 3.\ 4 = A\,2`. Here is a second
example of the failure of the Substitution Law for array elements.
$`A\,2 := 2.\ A\,(A\,2) := 3.\ A\,2 = 2`. This should equal $`\bot` because $`A\,2 = 3` just before
the final binary expression. But the Substitution Law says ... $`= A\,2 := 2.\ A\,2 = 2`.
The Substitution Law works only when the assignment has a simple name to the
left of $`:=`. Fortunately we can always rewrite an array element assignment in
that form. $`A\,i := e = A' = i \to e \mid A \land x' = x \land y' = y \land \ldots = A := i \to e \mid A`. ...
The only thing to remember about array element assignment is this: change
$`A\,i := e` to $`A := i \to e \mid A` before applying any programming theory. A
two-dimensional array element assignment $`A\,i\,j := e` must be changed to
$`A := (i; j) \to e \mid A`, and similarly for more dimensions. In program theory, an
array is a list variable, and array element assignment assigns the list
variable to a new list that is like the old list but differs in one item."
Records: "$`\mathit{person} = \text{“name”} \to \mathit{text} \mid \text{“age”} \to \mathit{nat}` ... a component (or
field) is assigned the same way we make an array element assignment. ... Just
as for array element assignment, the Substitution Law does not work for record
components. And the solution is also the same; just rewrite it like this:
$`p := \text{“age”} \to 18 \mid p`. No new theory is needed for records." An array is a
function $`\mathbb{N} \to \mathbb{Z}` ({uses "list_as_function"}[]); element assignment is
defined literally as the book's binary expression and proved equal to the
whole-array assignment $`A := i \to e \mid A` with $`i \to e \mid A` the function updated at
$`i`, which agrees with the {uses "selective_union"}[] of Function Theory. The
two examples are made precise: the first program equals its three assignments
(the final test holds) while the naive substitution gives $`\bot`; the second
program is $`\bot` while the naive substitution is $`A\,2 := 2`. The corrected
calculations go through the {uses "substitution_law"}[] for the whole-array
form ({uses "assignment_spec"}[]). Two-dimensional arrays and record
components are the same construction (one definitional lemma each).
:::

:::definition "while_loop" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Spec.WhileRefines, Aptop.ProgramTheory.Spec.whileRefines_iff, Aptop.ProgramTheory.Spec.whileRefines_iff_cases, Aptop.ProgramTheory.Spec.WhileRefines.mono, Aptop.ProgramTheory.Spec.whileRefines_false")
"The while-loop of several languages has a syntax similar to
$`\mathbf{while}\ b\ \mathbf{do}\ P\ \mathbf{od}`. ... We do not define the while-loop
as a specification the way we have defined previous programming notations.
Instead, if $`W` is an implementable specification, we consider the refinement
$`W \Leftarrow \mathbf{while}\ b\ \mathbf{do}\ P\ \mathbf{od}` to be an alternative notation
for the refinement $`W \Leftarrow \mathbf{if}\ b\ \mathbf{then}\ P.\ W\ \mathbf{else}\ \mathit{ok}`."
Accordingly `Spec.WhileRefines W b P` is *defined* as that refinement — a
refinement notation, not a specification. By Refinement by Cases it is
$`W \Leftarrow b \land (P.\ W)` together with $`W \Leftarrow \neg b \land \mathit{ok}`; the body may
be refined in place; and a loop whose condition never holds is $`\mathit{ok}`. The
least-fixed-point account of loops and the reference-section law
$`\mathbf{while}\ b\ \mathbf{do}\ P\ \mathbf{od} = t' \ge t \land \mathbf{if}\ b\ \mathbf{then}\ P.\ t := t+1.\ \mathbf{while} \ldots\ \mathbf{else}\ \mathit{ok}`
belong to Section 6.1.1 and are formalized in the `loop_definition` node of the
Recursion and Concurrency chapter (which builds on this one), where the two
accounts are also compared. Uses
{uses "specification_notations"}[] and {uses "refinement_by_steps_parts_cases"}[].
:::

:::theorem "while_list_summation" (parent := "programming_language_core") (tags := "programs, loops, hehner-5.2.0") (effort := "small") (lean := "Aptop.ProgramTheory.TimedListSummation.TLS, Aptop.ProgramTheory.TimedListSummation.assignS, Aptop.ProgramTheory.TimedListSummation.assignN, Aptop.ProgramTheory.TimedListSummation.tick, Aptop.ProgramTheory.TimedListSummation.assignS_seq, Aptop.ProgramTheory.TimedListSummation.assignN_seq, Aptop.ProgramTheory.TimedListSummation.tick_seq, Aptop.ProgramTheory.TimedListSummation.Bt, Aptop.ProgramTheory.TimedListSummation.cast_sub_succ_add_one, Aptop.ProgramTheory.TimedListSummation.whileRefines_Bt")
The book's example: "to prove
$`s' = s + \Sigma L[n;..\# L] \land t' = t + \# L - n \Leftarrow \mathbf{while}\ n \neq \# L\ \mathbf{do}\ s := s + L\,n.\ n := n+1.\ t := t+1\ \mathbf{od}`
prove instead
$`\ldots \Leftarrow \mathbf{if}\ n \neq \# L\ \mathbf{then}\ s := s + L\,n.\ n := n+1.\ t := t+1.\ (s' = s + \Sigma L[n;..\# L] \land t' = t + \# L - n)\ \mathbf{else}\ \mathit{ok}`."
The state carries the time $`t`, the sum $`s` and the index $`n`, with the
bound $`0 \le n \le \# L` explicit as in {uses "list_summation"}[]. Uses
{uses "while_loop"}[], {uses "time_variable"}[] and {uses "substitution_law"}[].
:::

:::proof "while_list_summation"
Three applications of the Substitution Law, then
$`\Sigma L[n;..\# L] = L\,n + \Sigma L[n+1;..\# L]` and $`(\# L - (n+1)) + 1 = \# L - n`
for $`n < \# L`; the exit case is $`\Sigma L[\# L;..\# L] = 0`.
:::

:::theorem "unbounded_bound" (parent := "programming_language_core") (tags := "programs, loops, time, hehner-5.2.0") (effort := "medium") (lean := "Aptop.ProgramTheory.UnboundedBound.XY, Aptop.ProgramTheory.UnboundedBound.assignX, Aptop.ProgramTheory.UnboundedBound.assignY, Aptop.ProgramTheory.UnboundedBound.tick, Aptop.ProgramTheory.UnboundedBound.assignX_seq, Aptop.ProgramTheory.UnboundedBound.assignY_seq, Aptop.ProgramTheory.UnboundedBound.tick_seq, Aptop.ProgramTheory.UnboundedBound.sumF, Aptop.ProgramTheory.UnboundedBound.sumF_succ, Aptop.ProgramTheory.UnboundedBound.E, Aptop.ProgramTheory.UnboundedBound.body, Aptop.ProgramTheory.UnboundedBound.refine_E, Aptop.ProgramTheory.UnboundedBound.whileRefines_E")
Exercise 320 (unbounded bound): in natural variables $`x`, $`y`,
$`\mathbf{while}\ \neg(x = y = 0)\ \mathbf{do}\ \mathbf{if}\ y > 0\ \mathbf{then}\ y := y - 1\ \mathbf{else}\ x := x - 1.\ \mathbf{new}\ n : \mathit{nat} \cdot y := n\ \mathbf{od}`
"decreases $`y` until it is 0; then it decreases $`x` by 1 and assigns an
arbitrary natural number to $`y`; ... and so on until both $`x` and $`y` are 0.
The problem is to find a time bound." Following the book, the arbitrary values
are the values of an arbitrary function $`f : \mathit{nat} \to \mathit{nat}` of $`x`, and
with $`s = \Sigma f[0;..x]` the refinement
$`t' = t + x + y + s \Leftarrow \mathbf{if}\ x = y = 0\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ \mathbf{if}\ y > 0\ \mathbf{then}\ y := y-1.\ t := t+1.\ t' = t+x+y+s\ \mathbf{else}\ x := x-1.\ y := f\,x.\ t := t+1.\ t' = t+x+y+s`
is proved "in three cases", and restated in while-loop notation: "the execution
time of the program is $`x + y + (\text{the sum of } x \text{ arbitrary natural numbers})`".
Uses {uses "while_loop"}[], {uses "time_variable"}[], {uses "substitution_law"}[]
and {uses "quantifier_numeric"}[].
:::

:::proof "unbounded_bound"
Case $`x = y = 0`: $`\mathit{ok}` gives $`t' = t` and $`s = 0`. Case $`y > 0`: the
Substitution Law twice, then $`t + 1 + x + (y-1) + s = t + x + y + s`. Case
$`x > 0 \land y = 0`: the Substitution Law three times, then
$`t + 1 + (x-1) + f(x-1) + \Sigma f[0;..x-1] = t + x + \Sigma f[0;..x]`.
:::

:::definition "exit_loop" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Spec.ExitLoopRefines, Aptop.ProgramTheory.Spec.exitLoopRefines_iff, Aptop.ProgramTheory.Spec.exitLoopRefines_iff_cases, Aptop.ProgramTheory.Spec.exitLoopRefines_ok_iff, Aptop.ProgramTheory.Spec.ExitLoopRefines.mono, Aptop.ProgramTheory.Spec.ExitLoopRefines.unroll, Aptop.ProgramTheory.Spec.DeepExitRefines, Aptop.ProgramTheory.Spec.deepExitRefines_iff, Aptop.ProgramTheory.Spec.DeepExitRefines.unroll, Aptop.ProgramTheory.Spec.DeepShallowRefines, Aptop.ProgramTheory.Spec.DeepShallowRefines.outer, Aptop.ProgramTheory.Spec.flagLoop, Aptop.ProgramTheory.Spec.setDone, Aptop.ProgramTheory.Spec.ExitLoopRefines.flag, Aptop.ProgramTheory.Spec.newVarInit_flagLoop, Aptop.ProgramTheory.Spec.ExitLoopExample.count_up")
"Some languages provide a command to jump out of the middle of a loop.
Suppose the loop $`\mathbf{do}\ P\ \mathbf{od}` with the additional syntax
$`\mathbf{exit\ when}\ b` allowed within $`P`, where $`b` is binary. ... As in
Subsection 5.2.0, we consider refinement by a loop with exits to be an
alternative notation. For example, if $`L` is an implementable specification,
then $`L \Leftarrow \mathbf{do}\ A.\ \mathbf{exit\ when}\ b.\ C\ \mathbf{od}` is an alternative
notation for $`L \Leftarrow A.\ \mathbf{if}\ b\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ C.\ L`. ...
$`\mathbf{exit}\ n\ \mathbf{when}\ b` ... means exit $`n` loops when $`b` is satisfied. For
example, $`P \Leftarrow \mathbf{do}\ A.\ \mathbf{do}\ B.\ \mathbf{exit}\ 2\ \mathbf{when}\ c.\ D\ \mathbf{od}.\ E\ \mathbf{od}`.
The refinement structure corresponding to this loop is $`P \Leftarrow A.\ Q`,
$`Q \Leftarrow B.\ \mathbf{if}\ c\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ D.\ Q` for some appropriately
defined $`Q`. ... The preceding example had a deep exit but no shallow exit,
leaving $`E` stranded in a dead area. Here is an example with both deep and
shallow exits. $`P \Leftarrow \mathbf{do}\ A.\ \mathbf{exit}\ 1\ \mathbf{when}\ b.\ C.\ \mathbf{do}\ D.\ \mathbf{exit}\ 2\ \mathbf{when}\ e.\ F.\ \mathbf{exit}\ 1\ \mathbf{when}\ g.\ H\ \mathbf{od}.\ I\ \mathbf{od}`.
The refinement structure corresponding to this loop is
$`P \Leftarrow A.\ \mathbf{if}\ b\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ C.\ Q`,
$`Q \Leftarrow D.\ \mathbf{if}\ e\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ F.\ \mathbf{if}\ g\ \mathbf{then}\ I.\ P\ \mathbf{else}\ H.\ Q`
for some appropriately defined $`Q`. Loops with exits can always be translated
easily to a refinement structure. But the reverse is not true; some refinement
structures require the introduction of new variables and even whole data
structures to encode them as loops with exits." Exactly as for the
{uses "while_loop"}[], the exit-loop is defined to be its refinement
structure, and $`\mathbf{exit}\ n` is handled by naming the inner loop, as the book
does; the two examples are the corresponding pairs of refinements. Proved: an
exit at the top of the body is $`\mathbf{while}\ \lnot b\ \mathbf{do}\ C\ \mathbf{od}`; the parts may
be refined in place; unrolling; and the book's remark that "a binary variable
can be introduced for the purpose of recording whether the goal has been
reached" — the exit-loop is translated to
$`\mathbf{new}\ \mathit{done} := \bot \cdot \mathbf{while}\ \lnot\mathit{done}\ \mathbf{do}\ A.\ \mathbf{if}\ b\ \mathbf{then}\ \mathit{done} := \top\ \mathbf{else}\ C\ \mathbf{od}`,
justified by the while-loop rule with {uses "variable_declaration"}[], and
declaring the flag recovers $`L` exactly. A small example,
$`x' = x \uparrow n \Leftarrow \mathbf{do}\ \mathbf{exit\ when}\ x \ge n.\ x := x+1\ \mathbf{od}`, is proved. The last
remark (refinement structures not expressible as exit-loops) is not
formalized. Uses {uses "refinement_by_steps_parts_cases"}[] and
{uses "specification_laws"}[].
:::

:::theorem "two_dimensional_search" (parent := "programming_language_core") (tags := "programs, search, time, hehner-5.2.2") (effort := "medium") (lean := "Aptop.ProgramTheory.TwoDimSearch.S2, Aptop.ProgramTheory.TwoDimSearch.assignI, Aptop.ProgramTheory.TwoDimSearch.assignJ, Aptop.ProgramTheory.TwoDimSearch.tick, Aptop.ProgramTheory.TwoDimSearch.assignI_seq, Aptop.ProgramTheory.TwoDimSearch.assignJ_seq, Aptop.ProgramTheory.TwoDimSearch.tick_seq, Aptop.ProgramTheory.TwoDimSearch.guard, Aptop.ProgramTheory.TwoDimSearch.memRows, Aptop.ProgramTheory.TwoDimSearch.memFrom, Aptop.ProgramTheory.TwoDimSearch.found, Aptop.ProgramTheory.TwoDimSearch.notFound, Aptop.ProgramTheory.TwoDimSearch.P, Aptop.ProgramTheory.TwoDimSearch.Q, Aptop.ProgramTheory.TwoDimSearch.R, Aptop.ProgramTheory.TwoDimSearch.not_memRows_self, Aptop.ProgramTheory.TwoDimSearch.memFrom_zero, Aptop.ProgramTheory.TwoDimSearch.memFrom_m, Aptop.ProgramTheory.TwoDimSearch.memFrom_succ, Aptop.ProgramTheory.TwoDimSearch.refine₁, Aptop.ProgramTheory.TwoDimSearch.refine₂, Aptop.ProgramTheory.TwoDimSearch.refine₃, Aptop.ProgramTheory.TwoDimSearch.refine₄, Aptop.ProgramTheory.TwoDimSearch.refine₅, Aptop.ProgramTheory.TwoDimSearch.L0, Aptop.ProgramTheory.TwoDimSearch.L1, Aptop.ProgramTheory.TwoDimSearch.compiled₀, Aptop.ProgramTheory.TwoDimSearch.compiled₁, Aptop.ProgramTheory.TwoDimSearch.compiled₂, Aptop.ProgramTheory.TwoDimSearch.within, Aptop.ProgramTheory.TwoDimSearch.within_mono, Aptop.ProgramTheory.TwoDimSearch.bookTR, Aptop.ProgramTheory.TwoDimSearch.bookTQ, Aptop.ProgramTheory.TwoDimSearch.book_timed_R_fails, Aptop.ProgramTheory.TwoDimSearch.TR, Aptop.ProgramTheory.TwoDimSearch.TR', Aptop.ProgramTheory.TwoDimSearch.TQ, Aptop.ProgramTheory.TwoDimSearch.TQ', Aptop.ProgramTheory.TwoDimSearch.timed₁, Aptop.ProgramTheory.TwoDimSearch.timed₂, Aptop.ProgramTheory.TwoDimSearch.timed₃, Aptop.ProgramTheory.TwoDimSearch.add_one_add_cast, Aptop.ProgramTheory.TwoDimSearch.timed₄, Aptop.ProgramTheory.TwoDimSearch.timed₅")
"To illustrate the preceding subsection, we can do Exercise 191: Write a
program to find a given item in a given 2-dimensional array. The execution
time must be linear in the product of the dimensions. Let the array be $`A`,
let its dimensions be $`n` by $`m`, and let the item we seek be $`x`. We will
indicate the position of $`x` in $`A` by the final values of natural variables
$`i` and $`j`. If $`x` occurs more than once, any of its positions will do. If it
does not occur, we will indicate that by $`i' = n`. The problem, except for
time, is $`P`: $`P = \mathbf{if}\ x : A\,(0,..n)\,(0,..m)\ \mathbf{then}\ x = A\,i'\,j'\ \mathbf{else}\ i' = n`
... $`Q = \mathbf{if}\ x : A\,(i,..n)\,(0,..m)\ \mathbf{then}\ x = A\,i'\,j'\ \mathbf{else}\ i' = n`
... $`R = \mathbf{if}\ x : A\,i\,(j,..m), A\,(i+1,..n)\,(0,..m)\ \mathbf{then}\ x = A\,i'\,j'\ \mathbf{else}\ i' = n`.
We now solve the problem in five easy pieces.
$`P \Leftarrow i := 0.\ i \le n \Rightarrow Q`;
$`i \le n \Rightarrow Q \Leftarrow \mathbf{if}\ i = n\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ i < n \Rightarrow Q`;
$`i < n \Rightarrow Q \Leftarrow j := 0.\ i < n \land j \le m \Rightarrow R`;
$`i < n \land j \le m \Rightarrow R \Leftarrow \mathbf{if}\ j = m\ \mathbf{then}\ i := i+1.\ i \le n \Rightarrow Q\ \mathbf{else}\ i < n \land j < m \Rightarrow R`;
$`i < n \land j < m \Rightarrow R \Leftarrow \mathbf{if}\ A\,i\,j = x\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ j := j+1.\ i < n \land j \le m \Rightarrow R`.
... To a compiler, after two uses of Refinement by Steps, the program appears
as $`P \Leftarrow i := 0.\ L0`, $`L0 \Leftarrow \mathbf{if}\ i = n\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ j := 0.\ L1`,
$`L1 \Leftarrow \mathbf{if}\ j = m\ \mathbf{then}\ i := i+1.\ L0\ \mathbf{else}\ \mathbf{if}\ A\,i\,j = x\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ j := j+1.\ L1`.
To add recursive time, ... we can get away with a single time increment placed
just before the test $`j = m`. ... The time remaining is at most the area
remaining to be searched." The array is a function, and the bunch membership
$`x : A\,(i,..n)\,(0,..m)` is the predicate that some $`A\,a\,b = x` with
$`i \le a < n`, $`b < m`. The five refinements are proved as stated and the
compiler's three pieces derived by {uses "refinement_by_steps_parts_cases"}[].
A correction, recorded: the book's timed refinements use the bounds
$`t' \le t + n \times m`, $`i \le n \Rightarrow t' \le t + (n-i) \times m` and
$`i < n \land j \le m \Rightarrow t' \le t + (n-i) \times m - j` both before and after the
increment. With one increment per iteration of $`L1` each row costs $`m+1`
increments (the tests $`j = 0, \ldots, m`), so the book's fourth timed refinement
is false in both branches — for $`n = 1`, $`m = 0` the program takes one time unit
where the bound allows none (`book_timed_R_fails`). The corrected bounds
$`t' \le t + n \times (m+1)`, $`i \le n \Rightarrow t' \le t + (n-i) \times (m+1)`,
$`i < n \land j \le m \Rightarrow t' \le t + (n-i) \times (m+1) - j` before the increment and
$`\ldots - j - 1` after it are proved in the same five pieces, with the time in
$`\mathit{xnat}` as in {uses "time_variable"}[]; the execution time is still linear
in the product of the dimensions. This example "illustrates the preceding
subsection", {uses "exit_loop"}[]. Uses {uses "specification_laws"}[].
:::

:::definition "for_loop" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Spec.ForRefines, Aptop.ProgramTheory.Spec.ForRefines.step, Aptop.ProgramTheory.Spec.ForRefines.exit, Aptop.ProgramTheory.Spec.forRefines_self, Aptop.ProgramTheory.Spec.iterSeq, Aptop.ProgramTheory.Spec.iterSeq_mono, Aptop.ProgramTheory.Spec.ForRefines.unroll, Aptop.ProgramTheory.Spec.forRefines_invariant")
"Let us use the syntax $`\mathbf{for}\ i := m;..n\ \mathbf{do}\ P\ \mathbf{od}` where $`i` is
a fresh name called the for-loop index, $`m` and $`n` are integer expressions such
that $`m \le n`, and $`P` is a specification ... iteration continues up to but
excluding $`i = n` ... $`i` is not a state variable (so it cannot be assigned
within $`P`), and the initial values of $`m` and $`n` control the iteration. ...
Specification $`F\,i` describes the computation from index $`i` to the end. ...
To prove $`F\,m \Leftarrow \mathbf{for}\ i := m;..n\ \mathbf{do}\ P\ \mathbf{od}` prove
$`F\,i \Leftarrow i : m,..n \land (P.\ F(i+1))` and $`F\,n \Leftarrow \mathit{ok}`." As with
{uses "while_loop"}[], `Spec.ForRefines F m n P` is *defined* as these two proof
obligations; the index is a parameter of the body and of the indexed
specification, and the bounds are natural numbers. The rule has the honest
consequence that $`F\,m` is refined by the $`n - m`-fold unrolling
$`P\,m.\ P(m+1).\ \ldots\ P(n-1).\ \mathit{ok}`. The invariant special case
"$`A\,m \Rightarrow A'\,n \Leftarrow \mathbf{for}\ i := m;..n\ \mathbf{do}\ i : m,..n \land A\,i \Rightarrow A'(i+1)\ \mathbf{od}`",
for which "there is nothing to prove", is proved once and for all. Uses
{uses "refinement_by_steps_parts_cases"}[].
:::

:::theorem "binary_exponentiation" (parent := "programming_language_core") (tags := "programs, loops, hehner-5.2.3") (effort := "small") (lean := "Aptop.ProgramTheory.BinaryExponentiation.XS, Aptop.ProgramTheory.BinaryExponentiation.assignX, Aptop.ProgramTheory.BinaryExponentiation.assignX_seq, Aptop.ProgramTheory.BinaryExponentiation.F, Aptop.ProgramTheory.BinaryExponentiation.forRefines_F, Aptop.ProgramTheory.BinaryExponentiation.refine_pow, Aptop.ProgramTheory.BinaryExponentiation.refine_pow_unrolled")
Exercise 179: "let $`x` be a natural variable and $`n` be a natural constant. The
binary exponentiation problem can be solved by some initialization and then a
for-loop: $`x' = 2^n \Leftarrow x := 1.\ \mathbf{for}\ i := 0;..n\ \mathbf{do}\ x := 2 \times x\ \mathbf{od}`.
To prove it, we need to find an indexed specification $`F\,i` such that
$`x' = 2^n \Leftarrow x := 1.\ F\,0`, $`F\,i \Leftarrow i : 0,..n \land (x := 2 \times x.\ F(i+1))`,
$`F\,n \Leftarrow \mathit{ok}`. The specification we want is $`F\,i = (x' = x \times 2^{n-i})`,
which says that the final product is the product so far times the remaining
factors. The three proofs are easy." Also the unrolled form. Uses
{uses "for_loop"}[] and {uses "substitution_law"}[].
:::

:::theorem "for_loop_timing" (parent := "programming_language_core") (tags := "programs, loops, time, hehner-5.2.3") (effort := "small") (lean := "Aptop.ProgramTheory.ForLoopTiming.TS, Aptop.ProgramTheory.ForLoopTiming.addT, Aptop.ProgramTheory.ForLoopTiming.addT_seq, Aptop.ProgramTheory.ForLoopTiming.F, Aptop.ProgramTheory.ForLoopTiming.forRefines_F, Aptop.ProgramTheory.ForLoopTiming.refine_time, Aptop.ProgramTheory.ForLoopTiming.forRefines_const")
"The time taken by the body of a for-loop may be a function $`f` of the
iteration $`i`. To prove $`t' = t + \Sigma i : m,..n \cdot f\,i \Leftarrow \mathbf{for}\ i := m;..n\ \mathbf{do}\ t' = t + f\,i\ \mathbf{od}`
define $`F\,i = (t' = t + \Sigma j : i,..n \cdot f\,j)` and prove
$`t' = t + \Sigma i : m,..n \cdot f\,i \Leftarrow F\,m`, $`F\,i \Leftarrow i : m,..n \land (t' = t + f\,i.\ F(i+1))`,
$`F\,n \Leftarrow \mathit{ok}`, all of which are easy. When the body takes constant time
$`c`, this simplifies to $`t' = t + (n-m) \times c \Leftarrow \mathbf{for}\ i := m;..n\ \mathbf{do}\ t' = t + c\ \mathbf{od}`."
Uses {uses "for_loop"}[], {uses "time_variable"}[] and {uses "quantifier_numeric"}[].
:::

:::theorem "add_one_to_each" (parent := "programming_language_core") (tags := "programs, loops, lists, hehner-5.2.3") (effort := "medium") (lean := "Aptop.ProgramTheory.AddOneToEach.LS, Aptop.ProgramTheory.AddOneToEach.assignL, Aptop.ProgramTheory.AddOneToEach.assignL_seq, Aptop.ProgramTheory.AddOneToEach.S, Aptop.ProgramTheory.AddOneToEach.F, Aptop.ProgramTheory.AddOneToEach.refine_S, Aptop.ProgramTheory.AddOneToEach.forRefines_F, Aptop.DataStructures.HList.length_contents_modify, Aptop.DataStructures.HList.at_modify_self, Aptop.DataStructures.HList.at_modify_ne")
Exercise 326: "add 1 to each item in a list. The specification $`S` is defined as
$`S = (\# L' = \# L \land \forall n : \square L \cdot L'\,n = L\,n + 1)`. Now we need a
specification $`F\,i` that describes the iterations from $`i` to the end: adding
1 to each item from index $`i` to (not including) $`\# L`:
$`F\,i = (\# L' = \# L \land (\forall n : 0,..i \cdot L'\,n = L\,n) \land (\forall n : i,..\# L \cdot L'\,n = L\,n + 1))`.
Then $`S = F\,0`. To prove $`F\,0 \Leftarrow \mathbf{for}\ i := 0;..\# L\ \mathbf{do}\ L := i \to L\,i + 1 \mid L\ \mathbf{od}`
we must prove two theorems: $`F\,i \Leftarrow i : 0,..\# L \land (L := i \to L\,i + 1 \mid L.\ F(i+1))`
and $`F(\# L) \Leftarrow \mathit{ok}`." The loop bound is the length of the list in the
initial state; since the body preserves the length, the specifications carry the
antecedent $`\# L = N` for a constant $`N`. The body is the list modification of
{uses "list_packaging"}[]. Uses {uses "for_loop"}[] and {uses "substitution_law"}[].
:::

:::proof "add_one_to_each"
The book's calculation: after the Substitution Law, $`\#(i \to L\,i + 1 \mid L) = \# L`;
divide the domain $`0,..i+1` into $`0,..i` and $`i`; for $`n : 0,..i` and for
$`n : i+1,..\# L` the modified list agrees with $`L`, and at $`i` it is $`L\,i + 1`.
:::

:::definition "go_to" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.GoTo.A, Aptop.ProgramTheory.GoTo.B, Aptop.ProgramTheory.GoTo.C, Aptop.ProgramTheory.GoTo.D, Aptop.ProgramTheory.GoTo.E, Aptop.ProgramTheory.GoTo.A_refines, Aptop.ProgramTheory.GoTo.B_refines, Aptop.ProgramTheory.GoTo.C_refines, Aptop.ProgramTheory.GoTo.D_refines")
"Suppose the fast exponentiation program $`z' = x^y` of Subsection 4.2.6
Exercise 180 were written as follows, using “⦂” for labeling the target of a
$`\mathbf{go\ to}` (written $`{:}` below):
$`A{:}\ z := 1.\ \mathbf{if}\ \mathit{even}\ y\ \mathbf{then}\ \mathbf{go\ to}\ C\ \mathbf{else}\ B{:}\ z := z \times x.\ y := y-1.\ C{:}\ \mathbf{if}\ y = 0\ \mathbf{then}\ \mathbf{go\ to}\ E\ \mathbf{else}\ D{:}\ x := x \times x.\ y := y/2.\ \mathbf{if}\ \mathit{even}\ y\ \mathbf{then}\ \mathbf{go\ to}\ D\ \mathbf{else}\ \mathbf{go\ to}\ B`.
Straight from the program, what needs to be proved is the following:
$`A \Leftarrow z := 1.\ \mathbf{if}\ \mathit{even}\ y\ \mathbf{then}\ C\ \mathbf{else}\ B`; $`B \Leftarrow z := z \times x.\ y := y-1.\ C`;
$`C \Leftarrow \mathbf{if}\ y = 0\ \mathbf{then}\ E\ \mathbf{else}\ D`;
$`D \Leftarrow x := x \times x.\ y := y/2.\ \mathbf{if}\ \mathit{even}\ y\ \mathbf{then}\ D\ \mathbf{else}\ B` for appropriately
defined $`A`, $`B`, $`C`, $`D`, and $`E`. The difficulty with $`\mathbf{go\ to}`, as with loop
constructs, is inventing specifications that were not recorded during program
construction. In this example, the appropriate specifications are:
$`B = \mathit{odd}\ y \Rightarrow z' = z \times x^y`, $`C = \mathit{even}\ y \Rightarrow z' = z \times x^y`,
$`D = \mathit{even}\ y \land y > 0 \Rightarrow z' = z \times x^y`." A label is a specification and a
$`\mathbf{go\ to}` is a call of it; the four refinements are proved on the state of
{uses "fast_exponentiation"}[] (mostly from its refinements), with $`A = z' = x^y`
and $`E = \mathit{ok}` — the book leaves those two to the reader. Cf. {uses "exit_loop"}[].
:::

:::definition "variable_declaration" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Spec.newVar, Aptop.ProgramTheory.Spec.newVarInit, Aptop.ProgramTheory.Spec.assignLocal, Aptop.ProgramTheory.Spec.liftNonlocal, Aptop.ProgramTheory.Spec.assignLocal_seq, Aptop.ProgramTheory.Spec.implementable_newVar, Aptop.ProgramTheory.Spec.not_implementable_newVar, Aptop.ProgramTheory.Spec.newVar_liftNonlocal, Aptop.ProgramTheory.Spec.newVarInit_eq, Aptop.ProgramTheory.Spec.newVar_newVar, Aptop.ProgramTheory.Spec.newVar_mono, Aptop.ProgramTheory.Spec.newVar_refines_newVarInit, Aptop.ProgramTheory.Spec.newVarInit_mono, Aptop.ProgramTheory.Spec.assignNonlocal, Aptop.ProgramTheory.Spec.assignNonlocal_seq, Aptop.ProgramTheory.ScopeExamples.YZ, Aptop.ProgramTheory.ScopeExamples.St, Aptop.ProgramTheory.ScopeExamples.example₁, Aptop.ProgramTheory.ScopeExamples.example₂, Aptop.ProgramTheory.ScopeExamples.example₃")
"We can express a variable declaration together with the specification to
which it applies as a binary expression in the initial and final state:
$`\mathbf{new}\ x : T \cdot P = \exists x, x' : T \cdot P`. Specification $`P` is an
expression in the initial and final values of all nonlocal (already declared)
variables plus the newly declared local variable. Specification
$`\mathbf{new}\ x : T \cdot P` is an expression in the nonlocal variables only. For a
variable declaration to be implementable, its type must be nonempty." In Lean
the state inside the scope is the product $`\sigma \times T` of the nonlocal state
and the local variable, and `Spec.newVar P` is literally $`\exists x, x' : T \cdot P`;
a nonlocal specification is lifted into the scope leaving the local variable
unchanged, and assignments inside the scope are to the local or to a nonlocal
variable. Proved: implementability for nonempty $`T` (and unimplementability
for empty $`T`), that declaring an unused variable changes nothing, the
initializing declaration $`\mathbf{new}\ x : T := e \cdot P = \exists x : e \cdot \exists x' : T \cdot P`
as a declaration followed by a local assignment, nesting
$`\mathbf{new}\ x, y : T \cdot P = \exists x, x', y, y' : T \cdot P`, monotonicity of both forms,
that an initializing declaration refines the declaration it initializes
($`\mathbf{new}\ x : T \cdot P \Leftarrow \mathbf{new}\ x : T := e \cdot P`, since fixing an
arbitrary initial value is a refinement), and the book's
examples in nonlocal integer variables $`y, z`:
$`\mathbf{new}\ x : \mathit{int} \cdot x := 2.\ y := x + z = (y' = 2 + z \land z' = z)`,
$`\mathbf{new}\ x : \mathit{int} \cdot y := x = (z' = z)` ("the initial value of the local
variable is an arbitrary value of its type"), and
$`\mathbf{new}\ x : \mathit{int} \cdot y := x - x = (y' = 0 \land z' = z)`. Uses
{uses "specification_notations"}[], {uses "quantifier_forall_exists"}[] and
{uses "substitution_law"}[].
:::

:::definition "variable_suspension" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Spec.frame, Aptop.ProgramTheory.Spec.frame_empty_top, Aptop.ProgramTheory.Spec.frame_singleton_eq, Aptop.ProgramTheory.Spec.frame_univ, Aptop.ProgramTheory.Spec.frame_ok, Aptop.ProgramTheory.Spec.frame_frame, Aptop.ProgramTheory.Spec.refines_frame, Aptop.ProgramTheory.Spec.frame_mono, Aptop.ProgramTheory.Spec.frame_cond, Aptop.ProgramTheory.Spec.frame_seq, Aptop.ProgramTheory.Spec.frame_assign, Aptop.ProgramTheory.ScopeExamples.assign_sum_eq_frame_newVar")
"We may wish, temporarily, to narrow our focus to a part of the state space.
... The frame notation is the formal way of saying “and all other variables
(even the ones we cannot say because they are covered by local declarations) are
unchanged”. If the state variables not included in the frame are $`w` and $`z`,
then $`\mathbf{frame}\ x, y \cdot P = P \land w' = w \land z' = z`." On states of
{uses "state_as_variables"}[], `Spec.frame xs P` conjoins $`P` with $`v' = v` for
every variable $`v` outside the frame. The book's remark that "if we had defined
$`\mathbf{frame}` first, we could have defined $`\mathit{ok}` and assignment formally
at the high level" — $`\mathit{ok} = \mathbf{frame} \cdot \top`, $`x := e = \mathbf{frame}\ x \cdot x' = e` —
is proved, together with: the full frame is no restriction, $`\mathbf{frame}\ xs \cdot \mathit{ok} = \mathit{ok}`,
nested frames intersect, a frame strengthens and is monotonic, a frame
distributes over $`\mathbf{if}`, a sequence of framed specifications refines the
framed sequence, and a framed variable may be assigned freely. The book's
example $`s := \Sigma L = \mathbf{frame}\ s \cdot \mathbf{new}\ n : \mathit{nat} \cdot s' = \Sigma L`
("first we reduce the state space to $`s`; ... next we introduce local variable
$`n`") is checked on the state of {uses "list_summation"}[]. Uses
{uses "variable_declaration"}[] and {uses "assignment_spec"}[].
:::

:::definition "time_dependence" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.TimeDependence.TD, Aptop.ProgramTheory.TimeDependence.assignT, Aptop.ProgramTheory.TimeDependence.assignDeadline, Aptop.ProgramTheory.TimeDependence.tick, Aptop.ProgramTheory.TimeDependence.assignT_seq, Aptop.ProgramTheory.TimeDependence.RespectsClock, Aptop.ProgramTheory.TimeDependence.respectsClock_assignDeadline, Aptop.ProgramTheory.TimeDependence.respectsClock_tick, Aptop.ProgramTheory.TimeDependence.respectsClock_cond, Aptop.ProgramTheory.TimeDependence.respectsClock_seq, Aptop.ProgramTheory.TimeDependence.not_respectsClock_assignT_const, Aptop.ProgramTheory.TimeDependence.waitUntil, Aptop.ProgramTheory.TimeDependence.respectsClock_waitUntil, Aptop.ProgramTheory.TimeDependence.waitUntil_case_ge, Aptop.ProgramTheory.TimeDependence.waitUntil_case_lt, Aptop.ProgramTheory.TimeDependence.waitUntil_refines, Aptop.ProgramTheory.TimeDependence.waitUntil_whileRefines, Aptop.ProgramTheory.TimeDependence.RealTime.RS, Aptop.ProgramTheory.TimeDependence.RealTime.assignT, Aptop.ProgramTheory.TimeDependence.RealTime.assignT_seq, Aptop.ProgramTheory.TimeDependence.RealTime.tick, Aptop.ProgramTheory.TimeDependence.RealTime.waitUntil, Aptop.ProgramTheory.TimeDependence.RealTime.waitUntil_le, Aptop.ProgramTheory.TimeDependence.RealTime.waitUntil_of_max, Aptop.ProgramTheory.TimeDependence.RealTime.waitUntil_refines, Aptop.ProgramTheory.TimeDependence.RealTime.not_exact_refines, Aptop.ProgramTheory.TimeDependence.SpaceDependence.SD, Aptop.ProgramTheory.TimeDependence.SpaceDependence.assignS, Aptop.ProgramTheory.TimeDependence.SpaceDependence.assignX, Aptop.ProgramTheory.TimeDependence.SpaceDependence.grow, Aptop.ProgramTheory.TimeDependence.SpaceDependence.shrink, Aptop.ProgramTheory.TimeDependence.SpaceDependence.RespectsSpace, Aptop.ProgramTheory.TimeDependence.SpaceDependence.respectsSpace_assignX, Aptop.ProgramTheory.TimeDependence.SpaceDependence.respectsSpace_ok, Aptop.ProgramTheory.TimeDependence.SpaceDependence.respectsSpace_read_example, Aptop.ProgramTheory.TimeDependence.SpaceDependence.respectsSpace_grow_shrink, Aptop.ProgramTheory.TimeDependence.SpaceDependence.RespectsSpace.bounded, Aptop.ProgramTheory.TimeDependence.SpaceDependence.not_respectsSpace_const")
"Some programming languages provide a clock, or a delay, or other
time-dependent features. Our examples have used the time variable $`t` as a
ghost, or auxiliary variable, never affecting the course of a computation. ...
But if there is a readable clock available as a time source during a
computation, it can be used to affect the computation. The assignment
$`\mathit{deadline} := t+5` is allowed, as is $`\mathbf{if}\ t \le \mathit{deadline}\ \mathbf{then} \ldots \mathbf{else} \ldots`.
But the assignment $`t := 5` is not allowed. We can look at the clock, but not
reset it arbitrarily; all assignments to $`t` must correspond to the passage of
time (according to some measure); otherwise $`t` would not represent the time.
... We may occasionally want to specify the passage of time. For example, we
may want the computation to “wait until time $`w`”. Let us invent a notation
for it, and define it formally as $`\mathbf{wait\ until}\ w = t := t \uparrow w`. Because we
are not allowed to reset the clock, $`t := t \uparrow w` is not acceptable as a
program until we refine it by a program. Letting time be an extended natural
and using recursive time,
$`\mathbf{wait\ until}\ w \Leftarrow \mathbf{if}\ t \ge w\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ t := t+1.\ \mathbf{wait\ until}\ w`
and we obtain a busy-wait loop. We can prove this refinement by cases. First,
$`t \ge w \land \mathit{ok} = t \ge w \land (t := t) \Rightarrow t := t \uparrow w`. Second,
$`t < w \land (t := t+1.\ t := t \uparrow w) = t+1 \le w \land (t := (t+1) \uparrow w) = t+1 \le w \land (t := w) = t < w \land (t := t \uparrow w) \Rightarrow t := t \uparrow w`.
... Our space variable $`s`, like the time variable $`t`, has so far been used to
prove things about space usage, not to affect the computation. ... Like $`t`,
$`s` can be read but not written arbitrarily." The clock discipline is the
predicate "the specification never decreases $`t`": $`\mathit{deadline} := t+5`,
$`t := t+1`, the clock-dependent conditional, sequential composition and
$`\mathbf{wait\ until}\ w` respect it, and $`t := 5` does not (from $`t = 7` it turns the
clock back). The busy-wait refinement is proved by the two cases exactly as
the book calculates them — the second uses $`t < w \Rightarrow t+1 \le w` in $`\mathit{xnat}`
and the {uses "substitution_law"}[] — and combined by
{uses "refinement_by_steps_parts_cases"}[]; it is also stated as the
{uses "while_loop"}[] $`\mathbf{while}\ t < w\ \mathbf{do}\ t := t+1\ \mathbf{od}`. "In programs
that depend on time, we should use the real time measure ... And we need a
slightly different definition of $`\mathbf{wait}\ \mathbf{until}\ w`, but we leave that as
Exercise 333(b)": "Now suppose that $`t` is a nonnegative extended real time
variable, and $`w` is a nonnegative extended real expression. Redefine
$`\mathbf{wait}\ \mathbf{until}\ w` appropriately, and refine it using the real time measure
(assume any positive operation time you need)." With the clock in $`\mathbb{R}_{\geq 0} \cup \{\infty\}`
and an operation time $`\delta` per iteration, the redefinition is: nothing
happens if $`t \geq w`, and otherwise the computation ends at the first test after
$`w`, $`w \leq t' \leq w + \delta` (`RealTime.waitUntil`); the exact $`t' = t \uparrow w` satisfies
it (`waitUntil_of_max`) but is not refined by a loop with positive operation
time (`not_exact_refines`, which overshoots), while the redefined specification
is: $`\mathbf{wait}\ \mathbf{until}\ w \Leftarrow \mathbf{if}\ t \geq w\ \mathbf{then}\ ok\ \mathbf{else}\ t := t + \delta.\ \mathbf{wait}\ \mathbf{until}\ w`
(`RealTime.waitUntil_refines`, for any $`\delta`; positivity only matters for
termination, which the recursive-call reading does not claim). "Our space
variable $`s`, like the time variable $`t`, has so far been used to prove things
about space usage, not to affect the computation. But if a program has space
usage information available to it, there is no harm in using that information.
Like $`t`, $`s` can be read but not written arbitrarily. All changes to $`s` must
correspond to changes in space usage." Space, unlike time, goes up and down, so
the discipline is a closure property rather than a monotonicity property:
`SpaceDependence.RespectsSpace` holds of specifications that leave $`s`
unchanged (reading it freely, `respectsSpace_assignX`,
`respectsSpace_read_example`), of the space-measure steps $`s := s + k` and
$`s := s - k` for a constant $`k` (`grow`, `shrink`), and is closed under
$`\mathbf{if}` and sequential composition. Its semantic content, the analogue of
$`t \leq t'`, is `RespectsSpace.bounded`: the change of $`s` is bounded
independently of the initial state — which an arbitrary $`s := 5` violates
(`not_respectsSpace_const`, the counterpart of `not_respectsClock_assignT_const`).
The space variable itself is modelled in the `space` node of the Program
Theory chapter (Section 4.3); recursion is not part of this closure. Uses
{uses "time_variable"}[] and {uses "recursive_time"}[].
:::

:::definition "assertions" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Assertions.AT, Aptop.ProgramTheory.Assertions.assignX, Aptop.ProgramTheory.Assertions.assignY, Aptop.ProgramTheory.Assertions.assignX_seq, Aptop.ProgramTheory.Assertions.assert, Aptop.ProgramTheory.Assertions.assert_of_holds, Aptop.ProgramTheory.Assertions.assert_of_not, Aptop.ProgramTheory.Assertions.assert_true, Aptop.ProgramTheory.Assertions.assert_refines_ensure, Aptop.ProgramTheory.Assertions.implementable_assert, Aptop.ProgramTheory.Assertions.implementable_assert', Aptop.ProgramTheory.Assertions.assert_seq_of_not, Aptop.ProgramTheory.Assertions.assert_seq_of_holds")
"As a safety check, some programming languages include the notation
$`\mathbf{assert}\ b` where $`b` is binary, to mean “$`b` is true”. ... It is
executed by checking that $`b` is true; if it is, execution continues normally,
but if not, an error message is printed and execution is suspended. ...
$`\mathbf{assert}\ b = \mathbf{if}\ b\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ \mathbf{screen}!\ \text{“error”}.\ \mathbf{wait\ until}\ \infty`.
If $`b` is true, $`\mathbf{assert}\ b` is the same as $`\mathit{ok}`. If $`b` is false, an
error message is printed, and execution cannot proceed in finite time to any
following actions." Output ($`\mathbf{screen}!`) is a Chapter 9 notation with no
counterpart here, and $`\mathbf{wait\ until}\ \infty` is $`t := \infty`; so the
else-branch is formalized as what the theory of Chapter 4 observes — the final
time is $`\infty` — on a state with a time variable, and the printed message is
not modelled. Proved: $`\mathbf{assert}\ b = \mathit{ok}` when $`b` holds and $`t' = \infty`
otherwise, $`\mathbf{assert}\ \top = \mathit{ok}` ("all assertions are redundant" in a
correct program), implementability with nondecreasing time, and that a false
assertion followed by $`P` starts $`P` at time $`\infty`. Uses
{uses "specification_notations"}[] and {uses "time_variable"}[].
:::

:::theorem "backtracking" (parent := "programming_language_core") (tags := "programs, backtracking, hehner-5.4.0") (effort := "small") (lean := "Aptop.ProgramTheory.Spec.ensure, Aptop.ProgramTheory.Spec.ensure_eq_cond, Aptop.ProgramTheory.Spec.ensure_of_holds, Aptop.ProgramTheory.Spec.ensure_true, Aptop.ProgramTheory.Spec.implementable_ensure_iff, Aptop.ProgramTheory.Spec.seq_ensure, Aptop.ProgramTheory.Spec.or_seq_ensure, Aptop.ProgramTheory.Spec.or_refines_left, Aptop.ProgramTheory.Spec.or_refines_right, Aptop.ProgramTheory.Assertions.choice, Aptop.ProgramTheory.Assertions.choice_ensure, Aptop.ProgramTheory.Assertions.implementable_choice")
"If $`P` and $`Q` are implementable specifications, so is $`P \lor Q`. ... We
could save this programming step by making disjunction a programming connective,
perhaps using the notation $`\mathbf{or}`. ... We introduce the notation
$`\mathbf{ensure}\ b` where $`b` is binary, to mean “make $`b` true without changing
anything”: $`\mathbf{ensure}\ b = \mathbf{if}\ b\ \mathbf{then}\ \mathit{ok}\ \mathbf{else}\ b \land \mathit{ok} = b \land \mathit{ok}`.
... When $`b` is false ... this is unimplementable (unless $`b` is identically
$`\top`). However, in combination with other constructs, the whole may be
implementable":
$`x := 0\ \mathbf{or}\ x := 1.\ \mathbf{ensure}\ x = 1 = (x' = 1 \land y' = y) = x := 1`.
Proved: both forms of $`\mathbf{ensure}`, $`\mathbf{ensure}\ \top = \mathit{ok}`,
$`\mathbf{ensure}\ b` is implementable iff $`b` holds in every state, $`\mathbf{ensure}`
refines $`\mathbf{assert}`, $`P.\ \mathbf{ensure}\ b` filters the results of $`P` by $`b`,
$`(P\ \mathbf{or}\ Q).\ \mathbf{ensure}\ b = (P.\ \mathbf{ensure}\ b)\ \mathbf{or}\ (Q.\ \mathbf{ensure}\ b)`
(the choice is made to satisfy the later $`\mathbf{ensure}`), $`P \lor Q \Leftarrow P`,
$`P \lor Q \Leftarrow Q`, and the book's example. Uses {uses "assertions"}[],
{uses "specification_implementability"}[] and {uses "substitution_law"}[].
:::

:::proof "backtracking"
The example: $`P.\ \mathbf{ensure}\ b` is $`P \land b'`; the disjunct $`x := 0` is
excluded by $`x' = 1`, leaving $`x := 1`.
:::

:::definition "value_expression" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Spec.value, Aptop.ProgramTheory.Spec.ValueDetermined, Aptop.ProgramTheory.Spec.valueDetermined_of_deterministic, Aptop.ProgramTheory.Spec.value_spec, Aptop.ProgramTheory.Spec.value_axiom, Aptop.ProgramTheory.Spec.value_assign, Aptop.ProgramTheory.Spec.value_impl, Aptop.ProgramTheory.Spec.ValueExamples.xinc, Aptop.ProgramTheory.Spec.ValueExamples.value_xinc, Aptop.ProgramTheory.Spec.ValueExamples.assignY_value, Aptop.ProgramTheory.Spec.ValueExamples.side_effect_ne")
"Let $`P` be a specification and $`e` be an expression in unprimed variables.
Then $`P\ \mathbf{value}\ e` expresses the value that would be obtained by executing
$`P` and then evaluating $`e`. But $`P` is not executed, and all variables are
unchanged. ... The value expression axiom is $`P.\ (P\ \mathbf{value}\ e) = e` except
that $`(P\ \mathbf{value}\ e)` is not subject to double-priming in sequential
composition, nor to substitution when using the Substitution Law. For example,
$`\top = x := x+1.\ (x := x+1\ \mathbf{value}\ x) = x = ((x := x+1\ \mathbf{value}\ x) = x+1)`.
... $`y := (x := x+1\ \mathbf{value}\ x) = y := x+1`. The expression $`P\ \mathbf{value}\ e` can be
implemented as follows. Replace each nonlocal variable within $`P` and $`e` that
is assigned within $`P` by a fresh local variable initialized to the value of the
nonlocal variable. Then execute the modified $`P` and evaluate the modified
$`e`. ... State changes resulting from the evaluation of an expression are called
“side-effects”. With side-effects, mathematical reasoning is not possible. ...
If a programming language allows side-effects, we have to turn them into main
effects before using any theory. For example, $`x := (P\ \mathbf{value}\ e)` becomes
$`(P.\ x := e)`." Model: $`P\ \mathbf{value}\ e` is a value $`e\,s'` for a final state $`s'` of
$`P` from the initial state (chosen with Hilbert's $`\varepsilon`); the axiom holds
under the explicit hypothesis that $`e` is determined on the outcomes of $`P` —
which the book's axiom assumes silently and which holds for every
deterministic program. Under it $`e' = (P\ \mathbf{value}\ e) \Leftarrow P`, a total
deterministic program's value is $`e` of its new state, and the implementation
by a local copy of the state is proved with {uses "variable_declaration"}[].
The two examples are computed; "becomes" is a translation of a language with
side effects, not an equality — $`y := (x := x+1\ \mathbf{value}\ x)` and
$`x := x+1.\ y := x` are shown to be different specifications. Uses
{uses "substitution_law"}[] and {uses "specification_laws"}[].
:::

:::definition "function_and_procedure" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Function.iterSeq_implementable, Aptop.ProgramTheory.Function.bexpBody, Aptop.ProgramTheory.Function.bexp, Aptop.ProgramTheory.Function.bexpBody_implementable, Aptop.ProgramTheory.Function.bexp_eq, Aptop.ProgramTheory.Procedure.AB, Aptop.ProgramTheory.Procedure.P, Aptop.ProgramTheory.Procedure.P_apply, Aptop.ProgramTheory.Procedure.body, Aptop.ProgramTheory.Procedure.P_refines, Aptop.ProgramTheory.Procedure.paramAsLocal, Aptop.ProgramTheory.Procedure.procedure_eq_newVarInit, Aptop.ProgramTheory.Procedure.Var, Aptop.ProgramTheory.Procedure.body₁, Aptop.ProgramTheory.Procedure.body₂, Aptop.ProgramTheory.Procedure.body₁_a, Aptop.ProgramTheory.Procedure.body₂_a, Aptop.ProgramTheory.Procedure.body₁_x_eq_body₂_x, Aptop.ProgramTheory.Procedure.body₁_a_ne_body₂_a")
"In many popular programming languages, a function is a combination of
assertion about the result, name of the function, parameters, scope control,
and value expression. It's a “package deal”. ... In our notations,
$`\mathit{bexp} = \langle n : \mathit{int} \cdot \mathbf{new}\ r : \mathit{int} := 1 \cdot \mathbf{for}\ i := 0;..n\ \mathbf{do}\ r := r \times 2\ \mathbf{od}.\ \mathbf{assert}\ r : \mathit{int}\ \mathbf{value}\ r \rangle`.
We present these programming features separately so that they can be
understood separately." The function is assembled from the separate parts —
parameter, initialized local variable, the unrolled {uses "for_loop"}[] of
{uses "binary_exponentiation"}[], and {uses "value_expression"}[] — and
$`\mathit{bexp}\ n = 2^n` is proved (the assertion $`r : \mathit{int}` holds by typing
and is omitted). "The procedure (or void function, or method) ... combines name
declaration, parameterization, and local scope. ... we may want a procedure
$`P` with parameter $`x` defined as $`P = \langle x : \mathit{int} \cdot a' < x < b' \rangle` ... We
can use procedure $`P` before we refine its body: $`P\,(a+1) = a' < a+1 < b'`. The
body is easily refined as $`a' < x < b' \Leftarrow a := x-1.\ b := x+1`. ... A procedure
and argument can be translated to a local variable and initial value.
$`\langle p : D \cdot B \rangle\ a = (\mathbf{new}\ p : D := a \cdot B)` if $`B` doesn't use $`p'` or
$`p :=`. ... Another kind of parameter, called a variable parameter ... stands
for a nonlocal variable to be supplied as argument.
$`\langle \mathbf{new}\ x : \mathit{int} \cdot a := 3.\ b := 4.\ x := 5 \rangle\ a = a := 3.\ b := 4.\ a := 5 = a' = 5 \land b' = 4`
... $`\langle \mathbf{new}\ x : \mathit{int} \cdot x := 5.\ b := 4.\ a := 3 \rangle\ a = a := 5.\ b := 4.\ a := 3 = a' = 3 \land b' = 4`
but the result is different. Variable parameters prevent the use of
specification, and they prevent any reasoning about the procedure by itself."
All of these are proved: the application $`P\,(a+1)`, the refinement, the
translation law (the parameter read as a constant inside the scope of the
local variable), and, with a variable parameter modelled as a body that is a
function of the variable name, the two results $`a' = 5 \land b' = 4` and
$`a' = 3 \land b' = 4`, equal for a fresh argument $`x` but different for the argument
$`a`. Uses {uses "function_notation"}[], {uses "variable_declaration"}[] and
{uses "assertions"}[].
:::

:::definition "alias" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Alias.Memory, Aptop.ProgramTheory.Alias.Memory.read, Aptop.ProgramTheory.Alias.Memory.assign, Aptop.ProgramTheory.Alias.Memory.retarget, Aptop.ProgramTheory.Alias.Memory.Aliased, Aptop.ProgramTheory.Alias.Memory.read_assign_self, Aptop.ProgramTheory.Alias.Memory.read_assign_of_addr_ne, Aptop.ProgramTheory.Alias.Memory.read_assign_alias, Aptop.ProgramTheory.Alias.Memory.aliased_retarget, Aptop.ProgramTheory.Alias.Memory.no_alias_iff_injective, Aptop.ProgramTheory.Alias.Memory.read_assign_of_injective, Aptop.ProgramTheory.Alias.assignSpec, Aptop.ProgramTheory.Alias.readEq, Aptop.ProgramTheory.Alias.twoNames, Aptop.ProgramTheory.Alias.twoNames_aliased, Aptop.ProgramTheory.Alias.assign_law_fails, Aptop.ProgramTheory.Alias.substitution_law_fails, Aptop.ProgramTheory.Alias.toMemory, Aptop.ProgramTheory.Alias.toMemory_read, Aptop.ProgramTheory.Alias.toMemory_assign, Aptop.ProgramTheory.Alias.toMemory_not_aliased, Aptop.ProgramTheory.Alias.alias_free_assign_law, Aptop.ProgramTheory.Alias.alias_free_substitution_law")
"Many popular programming languages present us with a model of computation in
which there is a memory consisting of a large number of individual storage
cells. Each cell contains a value. Via the programming language, cells have
names. ... In the picture, $`p` is a pointer variable that currently points to
array element $`A\,1`, and $`{*}p` is $`p` dereferenced; so $`{*}p` and $`A\,1` refer to the
same memory cell. Since variable $`i` currently has value $`2`, $`A\,i` and $`A\,2` refer
to the same cell. And $`r` is a variable parameter for which variable $`i` has been
supplied as argument, so $`r` and $`i` refer to the same cell. We see that a cell
may have zero, one, two, or more names. When a cell has two or more names that
are visible at the same time, the names are said to be “aliases”. As we have
seen with arrays, with value expressions, and with variable parameters,
aliasing prevents us from applying our theory of programming; neither the
definition of assignment nor the substitution law work. Chapter 4 introduced
our computing model with the deterministic function $`\mathit{address}` that maps
different names to different addresses, saying where each state variable is.
But aliasing maps more than one name to an address, breaking the model. ... If
we redraw our picture slightly, we see that there are two mappings: one from
names to cells, and one from cells to values. An assignment such as
$`p := (\mathit{address\ of}\ A\,3)` or $`i := 4` can change both mappings at once. An
assignment to one name can change the value indirectly referred to by another
name. To simplify the picture and eliminate the possibility of aliasing, we
eliminate the cells and allow a richer space of values. ... Pointer variables
can be replaced by index variables dedicated to one structure so that they can
be implemented as addresses. Variable parameters are unnecessary if functions
can return structured values. The simpler picture is perfectly adequate, and
the problem of aliasing disappears."

The two-mapping picture is `Memory Name Cell Val` (`addr`, `store`), with
reading and assignment through a name, pointer assignment `retarget` (which
creates an alias: after $`p := (\mathit{address\ of}\ a)`, $`{*}p` and $`a` are aliases),
and `Aliased`. Proved: an assignment to one alias changes the value read
through the other, so on a concrete memory with two names and one cell both
the definition of assignment $`x := e = x' = e \land y' = y` of
{uses "assignment_spec"}[] and the {uses "substitution_law"}[] fail
(`assign_law_fails`, `substitution_law_fails`: $`x := 1.\ (y = 1)` is $`\top` there,
not $`y = 1`). "Different names to different addresses" is `addr` injective,
equivalent to the absence of aliases, and then the assignment law holds. The
alias-free picture — "eliminate the cells", every name its own cell — is
exactly the state of {uses "state_as_variables"}[] (`toMemory`), on which the
Chapter 4 laws hold (`alias_free_assign_law`, `alias_free_substitution_law`).
The "richer space of values" — a list variable with an index variable in place
of a pointer, $`A\,i := e` as $`A := i \to e \mid A` — is the array model of
{uses "data_structures"}[] and is not repeated.
:::

:::theorem "probabilistic_programming" (parent := "programming_language_core") (tags := "probability, distribution, hehner-5.7") (effort := "medium") (lean := "Aptop.ProgramTheory.Probabilistic.Prob, Aptop.ProgramTheory.Probabilistic.ind, Aptop.ProgramTheory.Probabilistic.ind_true, Aptop.ProgramTheory.Probabilistic.ind_false, Aptop.ProgramTheory.Probabilistic.prob_ind, Aptop.ProgramTheory.Probabilistic.ind_not, Aptop.ProgramTheory.Probabilistic.ind_and, Aptop.ProgramTheory.Probabilistic.ind_or, Aptop.ProgramTheory.Probabilistic.PSpec, Aptop.ProgramTheory.Probabilistic.ofSpec, Aptop.ProgramTheory.Probabilistic.IsDistribution, Aptop.ProgramTheory.Probabilistic.pcond, Aptop.ProgramTheory.Probabilistic.pseq, Aptop.ProgramTheory.Probabilistic.avg, Aptop.ProgramTheory.Probabilistic.pseq_const_eq_avg, Aptop.ProgramTheory.Probabilistic.isDistribution_ofSpec_ok, Aptop.ProgramTheory.Probabilistic.isDistribution_ofSpec_det, Aptop.ProgramTheory.Probabilistic.tsum_succ_eq_one, Aptop.ProgramTheory.Probabilistic.not_summable_succ, Aptop.ProgramTheory.Probabilistic.geometric_distribution, Aptop.ProgramTheory.Probabilistic.isDistribution_pcond, Aptop.ProgramTheory.Probabilistic.pseq_eq_sum, Aptop.ProgramTheory.Probabilistic.isDistribution_pseq, Aptop.ProgramTheory.Probabilistic.pok, Aptop.ProgramTheory.Probabilistic.passign, Aptop.ProgramTheory.Probabilistic.assignX, Aptop.ProgramTheory.Probabilistic.ofSpec_ok, Aptop.ProgramTheory.Probabilistic.ofSpec_assign, Aptop.ProgramTheory.Probabilistic.ofSpec_cond, Aptop.ProgramTheory.Probabilistic.passign_pseq, Aptop.ProgramTheory.Probabilistic.ofSpec_assign_seq, Aptop.ProgramTheory.Probabilistic.isDistribution_passign, Aptop.ProgramTheory.Probabilistic.support_passign, Aptop.ProgramTheory.Probabilistic.ex₁, Aptop.ProgramTheory.Probabilistic.ex₁_eq, Aptop.ProgramTheory.Probabilistic.ex₁_zero, Aptop.ProgramTheory.Probabilistic.ex₁_one, Aptop.ProgramTheory.Probabilistic.ex₁_two, Aptop.ProgramTheory.Probabilistic.isDistribution_ex₁, Aptop.ProgramTheory.Probabilistic.support_ex₁, Aptop.ProgramTheory.Probabilistic.ex₂body, Aptop.ProgramTheory.Probabilistic.ex₂, Aptop.ProgramTheory.Probabilistic.ex₂_eq, Aptop.ProgramTheory.Probabilistic.isDistribution_ex₂, Aptop.ProgramTheory.Probabilistic.support_ex₂, Aptop.ProgramTheory.Probabilistic.avg_ex₂_eq, Aptop.ProgramTheory.Probabilistic.avg_ex₂_x, Aptop.ProgramTheory.Probabilistic.prob_ex₂_gt_three, Aptop.ProgramTheory.Probabilistic.isDistribution_pseq', Aptop.ProgramTheory.Probabilistic.geomDist, Aptop.ProgramTheory.Probabilistic.geomDist_succ, Aptop.ProgramTheory.Probabilistic.isDistribution_geomDist, Aptop.ProgramTheory.Probabilistic.hasSum_sq_geometric, Aptop.ProgramTheory.Probabilistic.avg_geomDist_sq")
"Probability Theory has been developed using the arbitrary convention that a
probability is a real number between $`0` and $`1` inclusive
$`\mathit{prob} = \S r : \mathit{real} \cdot 0 \leq r \leq 1` ... Accordingly, for this section only,
we add the axioms $`\top = 1`, $`\bot = 0`. With these axioms, binary operators can be
expressed arithmetically: $`\lnot x = 1 - x`, $`x \land y = x \times y`, and
$`x \lor y = x - x \times y + y`. A distribution is an expression whose value (for all
assignments of values to its variables) is a probability, and whose sum (over
all assignments of values to its variables) is $`1`. ... if $`n : \mathit{nat}{+}1`, then
$`2^{-n}` is a distribution because
$`(\forall n : \mathit{nat}{+}1 \cdot 2^{-n} : \mathit{prob}) \land (\Sigma n : \mathit{nat}{+}1 \cdot 2^{-n}) = 1`
... The specification $`n' = n{+}1` is not a distribution of $`n` and $`n'` because
there are infinitely many pairs of values that give $`n' = n{+}1` the value $`\top` or
$`1`, and so $`\Sigma n, n' \cdot n' = n{+}1 = \infty`. But for any fixed value of $`n`,
there is a single value of $`n'` that gives $`n' = n{+}1` the value $`\top` or $`1`, and so
$`\Sigma n' \cdot n' = n{+}1 = 1`. For any fixed value of $`n`, $`n' = n{+}1` is a one-point
distribution of $`n'`. Similarly, any implementable deterministic specification
is a one-point distribution of the final state. We generalize our programming
notations to allow probabilistic operands as follows.
$`ok = (x' = x) \times (y' = y) \times \ldots`, $`x := e = (x' = e) \times (y' = y) \times \ldots`,
$`\mathbf{if}\ b\ \mathbf{then}\ P\ \mathbf{else}\ Q = b \times P + (1 - b) \times Q`,
$`P.\ Q = \Sigma x'', y'', \ldots \cdot (\text{for } x', y', \ldots \text{ substitute } x'', y'', \ldots \text{ in } P) \times (\text{for } x, y, \ldots \text{ substitute } x'', y'', \ldots \text{ in } Q)`.
Since $`\bot = 0` and $`\top = 1`, the definitions of $`ok` and assignment have not
changed; they have just been expressed arithmetically. If $`b`, $`P`, and $`Q` are
binary, the definitions of $`\mathbf{if}\ b\ \mathbf{then}\ P\ \mathbf{else}\ Q` and $`P.Q` have not
changed. ... If $`b` is a probability of the initial state, and $`P` and $`Q` are
distributions of the final state, then $`\mathbf{if}\ b\ \mathbf{then}\ P\ \mathbf{else}\ Q` is a
distribution of the final state. If $`P` and $`Q` are distributions of the final
state, then $`P.Q` is a distribution of the final state. For example,
$`\mathbf{if}\ 1/3\ \mathbf{then}\ x := 0\ \mathbf{else}\ x := 1` means that with probability $`1/3` we
assign $`x` the value $`0`, and with the remaining probability $`2/3` we assign $`x` the
value $`1`. In one variable $`x`,
$`\mathbf{if}\ 1/3\ \mathbf{then}\ x := 0\ \mathbf{else}\ x := 1 = 1/3 \times (x' = 0) + (1 - 1/3) \times (x' = 1)`"
— evaluated at $`x' = 0, 1, 2` this is $`1/3`, $`2/3`, $`0`. "Here is a slightly more
elaborate example in one variable $`x`.
$`\mathbf{if}\ 1/3\ \mathbf{then}\ x := 0\ \mathbf{else}\ x := 1.\ \mathbf{if}\ x = 0\ \mathbf{then}\ \mathbf{if}\ 1/2\ \mathbf{then}\ x := x{+}2\ \mathbf{else}\ x := x{+}3\ \mathbf{else}\ \mathbf{if}\ 1/4\ \mathbf{then}\ x := x{+}4\ \mathbf{else}\ x := x{+}5`
$`= (x' = 2)/6 + (x' = 3)/6 + (x' = 5)/6 + (x' = 6)/2` ... Let $`P` be any distribution
of final states, and let $`e` be any number expression over initial states.
After execution of $`P`, the average value of $`e` is $`(P.\ e)`. ... After execution of
the previous example, the average value of $`x` is ...
$`= 1/6 \times 2 + 1/6 \times 3 + 1/6 \times 5 + 1/2 \times 6 = 4 + 2/3`. Let $`P` be any distribution
of final states, and let $`b` be any binary expression over initial states. After
execution of $`P`, the probability that $`b` is true is $`(P.\ b)`. Probability is just
the average value of a binary expression. For example, after execution of the
previous example, the probability that $`x` is greater than $`3` is ... $`= 2/3`. Most
of the laws, including all distribution laws and the Substitution Law, apply
without change to probabilistic specifications and programs."

Model notes. A probabilistic specification is `PSpec σ := σ → σ → ℝ`; the
axioms $`\top = 1`, $`\bot = 0` are the indicator `ind`, which embeds the binary
specifications of {uses "specification_notations"}[] (`ofSpec`), and the three
arithmetic laws for $`\lnot`, $`\land`, $`\lor` are proved for it. Sums over the
state space are `tsum` ($`\Sigma'`), the numeric quantifier of
{uses "quantifier_numeric"}[] over an infinite domain. "Distribution of the final
state" is `IsDistribution`: for each initial state the values are probabilities
with sum $`1`. Proved: `ok` and every deterministic specification are one-point
distributions; $`\Sigma n' \cdot n' = n{+}1 = 1`, and "$`\Sigma n, n' \cdot n' = n{+}1 = \infty`" as
non-summability over the pairs; the geometric distribution $`2^{-n}` on
$`\mathit{nat}{+}1`; `pcond` preserves distributions when $`b` is a probability; `pseq`
preserves distributions — first for $`P` with finitely many possible final states
(`isDistribution_pseq`, the case of all the examples), then in general
(`isDistribution_pseq'`, by interchanging the nonnegative double sum
$`\Sigma x'', x' \cdot P \times Q`); "the definitions have not changed" for `ok`,
assignment and `if` (`ofSpec_cond`), and for $`P.Q` with an assignment as $`P`, via
the probabilistic Substitution Law `passign_pseq` ({uses "substitution_law"}[],
{uses "specification_laws"}[]). The state is the book's "one variable $`x`", an
integer. Both worked examples are computed: the three values of the first, the
closed form of the second (a finite sum over the final values $`0, 1` of the
first), its distribution property, the average $`4 + 2/3` and the probability
$`2/3`, where the average $`(P.\ e)` is `avg` with `pseq_const_eq_avg` relating it to
$`P.\ e`. The average of $`n^2` under $`2^{-n}` is $`6` (`avg_geomDist_sq`, from Mathlib's
$`\Sigma n \cdot \binom{n+k}{k} r^n = 1/(1-r)^{k+1}` for $`k = 1, 2` and
$`(n{+}1)^2 = 2\binom{n+2}{2} - (n{+}1)`), with $`2^{-n}` on $`\mathit{nat}{+}1` as the
distribution `geomDist`.
:::

:::theorem "random_number_generators" (parent := "programming_language_core") (tags := "probability, random, time, hehner-5.7.0") (effort := "medium") (lean := "Aptop.ProgramTheory.Probabilistic.pdet, Aptop.ProgramTheory.Probabilistic.pdet_pseq, Aptop.ProgramTheory.Probabilistic.pdet_id_eq_ofSpec_ok, Aptop.ProgramTheory.Probabilistic.urand, Aptop.ProgramTheory.Probabilistic.randAssign, Aptop.ProgramTheory.Probabilistic.hasSum_urand, Aptop.ProgramTheory.Probabilistic.prob_urand, Aptop.ProgramTheory.Probabilistic.randAssign_id, Aptop.ProgramTheory.Probabilistic.sumDist, Aptop.ProgramTheory.Probabilistic.freshForm, Aptop.ProgramTheory.Probabilistic.freshForm_eq, Aptop.ProgramTheory.Probabilistic.twoRand, Aptop.ProgramTheory.Probabilistic.support_randAssign_two, Aptop.ProgramTheory.Probabilistic.twoRand_eq, Aptop.ProgramTheory.Probabilistic.pcond_rand_two, Aptop.ProgramTheory.Probabilistic.randLt, Aptop.ProgramTheory.Probabilistic.randLt_eq, Aptop.ProgramTheory.Probabilistic.randLt_eq', Aptop.ProgramTheory.Probabilistic.prob_dice_eq, Aptop.ProgramTheory.Probabilistic.prob_dice_ne, Aptop.ProgramTheory.Probabilistic.diceBody, Aptop.ProgramTheory.Probabilistic.tdist, Aptop.ProgramTheory.Probabilistic.diceBody_tdist, Aptop.ProgramTheory.Probabilistic.tdist_add, Aptop.ProgramTheory.Probabilistic.isDistribution_tdist, Aptop.ProgramTheory.Probabilistic.avg_tdist")
"Many programming languages provide a random number generator (sometimes
called a “pseudo-random number generator”). The usual notation is functional,
and the usual result is a value whose distribution is uniform (constant) over a
nonempty finite range. If $`n : \mathit{nat}{+}1`, we use the notation $`\mathit{rand}\ n` for a
generator that produces natural numbers uniformly distributed over the range
$`0,..n`. So $`\mathit{rand}\ n` has value $`r` with probability $`(r : 0,..n) / n`.
Functional notation for a random number generator is inconsistent. Since $`x = x`
is a law, we should be able to simplify $`\mathit{rand}\ n = \mathit{rand}\ n` to $`\top`, but we
cannot because the two occurrences of $`\mathit{rand}\ n` might generate different
numbers. ... To restore consistency, we replace each use of $`\mathit{rand}` with a
fresh variable before we do anything else. We can replace $`\mathit{rand}\ n` with
integer variable $`r` whose value has probability $`(r : 0,..n) / n`. ... For
example, in one state variable $`x`,
$`x := \mathit{rand}\ 2.\ x := x + \mathit{rand}\ 3 = \Sigma r : 0,..2 \cdot \Sigma s : 0,..3 \cdot (x := r)/2.\ (x := x + s)/3`
$`= (\Sigma r : 0,..2 \cdot \Sigma s : 0,..3 \cdot (x' = r{+}s)) / 6 = (x' = 0)/6 + (x' = 1)/3 + (x' = 2)/3 + (x' = 3)/6`
which says that $`x'` is $`0` with probability $`1/6`, $`1` with probability $`1/3`, $`2`
with probability $`1/3`, $`3` with probability $`1/6`, and any other value with
probability $`0`. Whenever $`\mathit{rand}` occurs in the context of a simple equation,
such as $`r = \mathit{rand}\ n`, we don't need to introduce a variable for it, since one is
supplied. We just replace the deceptive equation with $`(r : 0,..n) / n`. For
example, $`x := \mathit{rand}\ 2.\ x := x + \mathit{rand}\ 3 = (x' : 0,..2)/2.\ (x' : x + (0,..3))/3`
$`= \Sigma x'' \cdot (x'' : 0,..2)/2 \times (x' : x'' + (0,..3))/3 = \ldots = (x' = 0)/6 + (x' = 1)/3 + (x' = 2)/3 + (x' = 3)/6`
as before. And $`\mathbf{if}\ \mathit{rand}\ 2\ \mathbf{then}\ A\ \mathbf{else}\ B` can be replaced by
$`\mathbf{if}\ 1/2\ \mathbf{then}\ A\ \mathbf{else}\ B`. ... $`\mathit{rand}\ 8 < 3` has binary value $`b` with
distribution $`\Sigma r : 0,..8 \cdot (b = (r < 3)) / 8 = (b = \top) \times 3/8 + (b = \bot) \times 5/8 = 5/8 - b/4`
which says that $`b` is $`\top` with probability $`3/8`, and $`\bot` with probability
$`5/8`. ... Exercise 351 asks: If you repeatedly throw a pair of six-sided dice,
how long does it take until the dice are equal? Using $`u` and $`v` for the dice
and $`t` for recursive time, the program is
$`u' = v' \Leftarrow u := (\mathit{rand}\ 6) + 1.\ v := (\mathit{rand}\ 6) + 1.\ \mathbf{if}\ u = v\ \mathbf{then}\ ok\ \mathbf{else}\ t := t{+}1.\ u' = v'`.
Each iteration, with probability $`5/6` we keep going, and with probability $`1/6`
we stop. So we offer the hypothesis that (for finite $`t`) the execution time has
the distribution $`(t' \geq t) \times (5/6)^{t'-t} \times 1/6`. To prove it, let's start with
the implementation. ... $`= 6 \times (t' = t)/36 + 30 \times (t' \geq t{+}1) \times (5/6)^{t'-t-1} / 6 / 36`
$`= (t' = t)/6 + (t' \geq t{+}1) \times (5/6)^{t'-t} / 6 = (t' \geq t) \times (5/6)^{t'-t} \times 1/6`
which is the distribution we hypothesized, and that completes the proof. The
average value of $`t'` is $`(t' \geq t) \times (5/6)^{t'-t} \times 1/6.\ t = t + 5`, so on
average it takes $`5` additional throws of the dice (after the first) to get an
equal pair."

Model notes, on top of {uses "probabilistic_programming"}[]. $`\mathit{rand}\ n` by
itself is the uniform distribution `urand` on $`0,..n` ({uses "bunch_interval"}[]),
a distribution for $`n \geq 1`; $`x := e\,(\mathit{rand}\ n)` is the book's replacement by a
fresh variable summed over $`0,..n` (`randAssign`), and `randAssign_id` is the
"deceptive equation" reading $`(x' : 0,..n)/n`. Both computations of
$`x := \mathit{rand}\ 2.\ x := x + \mathit{rand}\ 3` are proved to give the stated distribution: the
fresh-variable double sum (`freshForm_eq`) and the sequential composition of
the two replaced assignments (`twoRand_eq`, a finite sum over the final
values $`0, 1` of the first); the $`\mathbf{if}\ \mathit{rand}\ 2` replacement and the
$`\mathit{rand}\ 8 < 3` distribution in both forms are proved with $`b` a proposition. For
the dice, the book's calculation sums out the dice $`u'', v''` and then reads the
result as a distribution of $`t'` alone, dropping the final values of $`u`, $`v`; this
is formalized in two layers. The dice layer: a throw of two dice has $`36`
equiprobable outcomes in $`1,..7 \times 1,..7`, and the probabilities of $`u = v` and
$`u \neq v` are $`1/6` and $`5/6`. The time layer, on the finite recursive-time variable
$`t : \mathit{nat}` ({uses "recursive_time"}[]; the book says "for finite $`t`"): the loop
body with the dice summed out is $`\mathbf{if}\ 1/6\ \mathbf{then}\ ok\ \mathbf{else}\ t := t{+}1.\ H`
(`diceBody`, using the Substitution Law `pdet_pseq`, {uses "substitution_law"}[]),
and the hypothesis `tdist` is proved to be its fixed point (`diceBody_tdist`,
the book's last three lines), a distribution of $`t'` (a shifted geometric
series), with average $`t + 5` (`avg_tdist`, from $`\Sigma n \cdot n\,(5/6)^n = 30`). The
blackjack Exercise 344 (pp. 88–89) is the next node.
:::

:::theorem "blackjack" (parent := "programming_language_core") (tags := "probability, random, exercise-344, hehner-5.7.0") (effort := "medium") (lean := "Aptop.ProgramTheory.Probabilistic.card, Aptop.ProgramTheory.Probabilistic.card_card, Aptop.ProgramTheory.Probabilistic.hasSum_uniform, Aptop.ProgramTheory.Probabilistic.prob_uniform, Aptop.ProgramTheory.Probabilistic.deal, Aptop.ProgramTheory.Probabilistic.secondCard, Aptop.ProgramTheory.Probabilistic.sum_ind_eq_interval, Aptop.ProgramTheory.Probabilistic.randAssign_deal, Aptop.ProgramTheory.Probabilistic.randAssign_secondCard, Aptop.ProgramTheory.Probabilistic.isDistribution_deal, Aptop.ProgramTheory.Probabilistic.isDistribution_secondCard, Aptop.ProgramTheory.Probabilistic.support_deal, Aptop.ProgramTheory.Probabilistic.under7Body, Aptop.ProgramTheory.Probabilistic.game7, Aptop.ProgramTheory.Probabilistic.isDistribution_game7, Aptop.ProgramTheory.Probabilistic.dist7, Aptop.ProgramTheory.Probabilistic.game7_eq_sum, Aptop.ProgramTheory.Probabilistic.game7_eq, Aptop.ProgramTheory.Probabilistic.xHand, Aptop.ProgramTheory.Probabilistic.yHand, Aptop.ProgramTheory.Probabilistic.xWins, Aptop.ProgramTheory.Probabilistic.yWins, Aptop.ProgramTheory.Probabilistic.xWins_iff, Aptop.ProgramTheory.Probabilistic.yWins_iff, Aptop.ProgramTheory.Probabilistic.tie, Aptop.ProgramTheory.Probabilistic.tie_iff, Aptop.ProgramTheory.Probabilistic.sum_ind, Aptop.ProgramTheory.Probabilistic.probXWins, Aptop.ProgramTheory.Probabilistic.probYWins, Aptop.ProgramTheory.Probabilistic.probTie, Aptop.ProgramTheory.Probabilistic.probXWins_eq, Aptop.ProgramTheory.Probabilistic.probYWins_eq, Aptop.ProgramTheory.Probabilistic.probTie_eq, Aptop.ProgramTheory.Probabilistic.probs_sum, Aptop.ProgramTheory.Probabilistic.under_succ_beats, Aptop.ProgramTheory.Probabilistic.under_beats_succ, Aptop.ProgramTheory.Probabilistic.under_eight_best, Aptop.ProgramTheory.Probabilistic.BJ, Aptop.ProgramTheory.Probabilistic.randDeal, Aptop.ProgramTheory.Probabilistic.pseq_randDeal, Aptop.ProgramTheory.Probabilistic.dealC, Aptop.ProgramTheory.Probabilistic.dealD, Aptop.ProgramTheory.Probabilistic.setX, Aptop.ProgramTheory.Probabilistic.setY, Aptop.ProgramTheory.Probabilistic.game, Aptop.ProgramTheory.Probabilistic.final, Aptop.ProgramTheory.Probabilistic.game_eq, Aptop.ProgramTheory.Probabilistic.xWinsState, Aptop.ProgramTheory.Probabilistic.avg_game, Aptop.ProgramTheory.Probabilistic.prob_xWins_game")
"Exercise 344 is a simplified version of blackjack. You are dealt a card from a
deck; its value is in the range $`1` through $`13` inclusive. You may stop with just
one card, or have a second card if you want. Your object is to get a total as
near as possible to $`14`, but not over $`14`. Your strategy is to take a second
card if the first is under $`7`. Assuming each card value has equal probability
(actually, the second card drawn has a diminished probability of having the
same value as the first card drawn, but let's ignore that complication), we
represent a card as $`(\mathit{rand}\ 13) + 1`. In one variable $`x`, the game is
$`x := (\mathit{rand}\ 13) + 1.\ \mathbf{if}\ x < 7\ \mathbf{then}\ x := x + (\mathit{rand}\ 13) + 1\ \mathbf{else}\ ok`
$`= (x' : (0,..13){+}1)/13.\ \mathbf{if}\ x < 7\ \mathbf{then}\ (x' : x + (0,..13){+}1)/13\ \mathbf{else}\ x' = x`
$`= \Sigma x'' \cdot (x'' : 1,..14)/13 \times ((x'' < 7) \times (x' : x''{+}1,..x''{+}14)/13 + (x'' \geq 7) \times (x' = x''))`
by several omitted steps
$`= ((2 \leq x' < 7) \times (x' - 1) + (7 \leq x' < 14) \times 19 + (14 \leq x' < 20) \times (20 - x')) / 169`.
That is the distribution of $`x'` if we use the “under 7” strategy. We can
similarly find the distribution of $`x'` if we use the “under 8” strategy, or any
other strategy. But which strategy is best? To compare two strategies, we play
both of them at once. Player $`x` will play “under $`n`” and player $`y` will play
“under $`n{+}1`” using exactly the same cards $`c` and $`d` (the result would be no
different if they used different cards, but it would require more variables).
Here is the new game, followed by the assertion that $`x` wins:
$`c := (\mathit{rand}\ 13) + 1.\ d := (\mathit{rand}\ 13) + 1.\ \mathbf{if}\ c < n\ \mathbf{then}\ x := c{+}d\ \mathbf{else}\ x := c.\ \mathbf{if}\ c < n{+}1\ \mathbf{then}\ y := c{+}d\ \mathbf{else}\ y := c.\ y' < x' \leq 14 \lor x' \leq 14 < y'`
Replace $`\mathit{rand}` and use the Functional-Imperative Law twice. ... Use the
Substitution Law twice. ...
$`= (c' : (0,..13){+}1 \land d' : (0,..13){+}1 \land x' = x \land y' = y) / 169.\ c = n \land d > 14 - n`
$`= \Sigma d : 1,..14 \cdot (d > 14 - n)/169 = (n - 1) / 169`. The probability that $`x` wins
is $`(n - 1) / 169`. By similar calculations we can find that the probability
that $`y` wins is $`(14 - n) / 169`, and the probability of a tie is $`12/13`. For
$`n < 8`, “under $`n{+}1`” beats “under $`n`”. For $`n \geq 8`, “under $`n`” beats “under
$`n{+}1`”. So “under 8” beats both “under 7” and “under 9”."

Model notes, on top of {uses "random_number_generators"}[] and
{uses "probabilistic_programming"}[]. A dealt card $`x := (\mathit{rand}\ 13) + 1` is the
uniform distribution `deal` on $`1,..14`, proved equal to the fresh-variable
replacement `randAssign 13`, and likewise the second card; both are
distributions. The “under 7” game `game7` is the probabilistic program
$`\mathit{deal}.\ \mathbf{if}\ x < 7\ \mathbf{then}\ \mathit{secondCard}\ \mathbf{else}\ ok`; it is a distribution, its
sum form is the book's $`\Sigma x''` line (`game7_eq_sum`), and the "several
omitted steps" are carried out (`game7_eq`): a finite sum over the $`13` first
cards, evaluated for each $`x'` in $`2,..20` and shown to vanish elsewhere,
giving exactly the book's closed form `dist7`. For the two-player game the
book's reduction of the winning assertion is proved for cards $`c, d : 1,..14`
and $`1 \leq n \leq 13` — `xWins_iff` ($`c = n \land d > 14 - n`), `yWins_iff`
($`c = n \land d \leq 14 - n`) and `tie_iff` ($`c \neq n`) — and the probabilities are the
counts over the $`169` equiprobable card pairs (the book's own last line
$`\Sigma d : 1,..14 \cdot (d > 14 - n)/169`): `probXWins_eq` $`= (n-1)/169`, `probYWins_eq`
$`= (14-n)/169`, `probTie_eq` $`= 12/13`, summing to $`1`; then `under_succ_beats`
($`n < 8`), `under_beats_succ` ($`n \geq 8`) and `under_eight_best` (“under 8” beats
“under 7” as player $`y` with $`n = 7`, and “under 9” as player $`x` with $`n = 8`). The
four-variable probabilistic program of the two-player game is also built
(`game`, on the state $`c, d, x, y`): the two deals are fresh-variable sums
(`randDeal`, the book's replacement of $`\mathit{rand}`), the two conditional
assignments are folded by the Functional-Imperative Law into deterministic
steps (`setX`, `setY`), and the probabilistic Substitution Law for a random
assignment (`pseq_randDeal`, the analogue of {uses "substitution_law"}[])
evaluates the program to the sum over the $`169` card pairs (`game_eq`,
`avg_game`); `prob_xWins_game` is then the book's $`(P.\ b)` reading of "the
probability that $`x` wins", $`(n-1)/169`, for the program itself. The
equal-probability idealization is the book's.
:::

:::theorem "information" (parent := "programming_language_core") (tags := "probability, information, entropy, hehner-5.7.1") (effort := "small") (lean := "Aptop.ProgramTheory.Probabilistic.info, Aptop.ProgramTheory.Probabilistic.entro, Aptop.ProgramTheory.Probabilistic.prob_even_rand_eight, Aptop.ProgramTheory.Probabilistic.prob_rand_eight_eq_five, Aptop.ProgramTheory.Probabilistic.prob_rand_eight_lt_eight, Aptop.ProgramTheory.Probabilistic.info_half, Aptop.ProgramTheory.Probabilistic.info_eighth, Aptop.ProgramTheory.Probabilistic.info_one, Aptop.ProgramTheory.Probabilistic.info_seven_eighths, Aptop.ProgramTheory.Probabilistic.info_seven_eighths_bounds, Aptop.ProgramTheory.Probabilistic.entro_eq_binEntropy_div, Aptop.ProgramTheory.Probabilistic.entro_half, Aptop.ProgramTheory.Probabilistic.entro_symm, Aptop.ProgramTheory.Probabilistic.entro_eighth_eq, Aptop.ProgramTheory.Probabilistic.entro_eighth_bounds, Aptop.ProgramTheory.Probabilistic.entro_le_one, Aptop.ProgramTheory.Probabilistic.entro_eq_one_iff")
"There is a close connection between information and probability. If a binary
expression has probability $`p` of being true, and you evaluate it, and it turns
out to be true, then the amount of information in bits that you have just
learned is $`\mathit{info}\ p`, defined as $`\mathit{info}\ p = -\log p` where $`\log` is the binary
(base $`2`) logarithm. For example, $`\mathit{even}\ (\mathit{rand}\ 8)` has probability $`1/2` of
being true. If we evaluate it and find that it is true, we have just learned
$`\mathit{info}\ (1/2) = -\log (1/2) = \log 2 = 1` bit of information; we have learned that
the rightmost bit of the random number we were given is $`0`. ... If we test
$`\mathit{rand}\ 8 = 5`, which has probability $`1/8` of being true, and we find that it is
true, we learn $`\mathit{info}\ (1/8) = -\log (1/8) = \log 8 = 3` bits, which is the entire
random number in binary. If we find that $`\mathit{rand}\ 8 = 5` is false, we learn
$`\mathit{info}\ (7/8) = -\log (7/8) = \log 8 - \log 7 = 3 - 2.80736 = 0.19264` approximately
bits; we learn that the random number isn't $`5`, but it could be any of $`7`
others. Suppose we test $`\mathit{rand}\ 8 < 8`. Since it is certain to be true, there is
really no point in making this test; we learn $`\mathit{info}\ 1 = -\log 1 = -0 = 0`. In
$`\mathbf{if}\ b\ \mathbf{then}\ P\ \mathbf{else}\ Q`, suppose $`b` has probability $`p` of being true.
When it is true, we learn $`\mathit{info}\ p` bits, and this happens with probability $`p`.
When it is false, we learn $`\mathit{info}\ (1-p)` bits, and this happens with probability
$`(1-p)`. The average amount of information gained, called the entropy, is
$`\mathit{entro}\ p = p \times \mathit{info}\ p + (1-p) \times \mathit{info}\ (1-p)`. For examples,
$`\mathit{entro}\ (1/2) = 1`, and $`\mathit{entro}\ (1/8) = \mathit{entro}\ (7/8) = 0.54356` approximately.
Since $`\mathit{entro}\ p` is at its maximum when $`p = 1/2`, we learn most on average, and
make the most efficient use of the test, if its probability is near $`1/2`. For
example, in the binary search problem of Subsection 4.2.5, we could have divided
the remaining search interval anywhere, but for the best average execution
time, we split it into two parts having equal probabilities of finding the item
we seek. And in the fast exponentiation problem of Subsection 4.1.2, it is
better on average to test $`\mathit{even}\ y` rather than $`y = 0` if we have a choice."

Model notes. `info` is $`-\log_2` (`Real.logb 2`) and `entro` is its average as
defined; `entro_eq_binEntropy_div` identifies it with Mathlib's binary entropy
in nats divided by $`\log 2`. The three test probabilities are computed from the
uniform distribution of {uses "random_number_generators"}[] on
{uses "probabilistic_programming"}[]; $`\mathit{info}\ (1/2) = 1`, $`\mathit{info}\ (1/8) = 3`,
$`\mathit{info}\ 1 = 0` and $`\mathit{info}\ (7/8) = \log 8 - \log 7` are exact, and the
approximate values are proved as bounds $`0.19 < \mathit{info}\ (7/8) < 0.2` (from
$`2^{19} < (8/7)^{100}` and $`(8/7)^5 < 2`) and $`0.54 < \mathit{entro}\ (1/8) < 0.55`;
$`\mathit{entro}\ (1/2) = 1`, $`\mathit{entro}\ p = \mathit{entro}\ (1-p)`, and the maximum:
$`\mathit{entro}\ p \leq 1` for every $`p`, with equality exactly at $`p = 1/2`
(`Real.binEntropy_le_log_two`, `Real.binEntropy_eq_log_two`). The remarks on
{uses "binary_search"}[] and {uses "fast_exponentiation"}[] are not
formalized.
:::

:::theorem "functional_programming" (parent := "programming_language_core") (tags := "functional, refinement, hehner-5.8") (effort := "medium") (lean := "Aptop.ProgramTheory.Functional.dom, Aptop.ProgramTheory.Functional.sumFn, Aptop.ProgramTheory.Functional.zero_mem_sumFn_dom, Aptop.ProgramTheory.Functional.sum_eq, Aptop.ProgramTheory.Functional.domain_split, Aptop.ProgramTheory.Functional.orElse_lam_lam, Aptop.ProgramTheory.Functional.sumFn_orElse, Aptop.ProgramTheory.Functional.left_part, Aptop.ProgramTheory.Functional.right_part, Aptop.ProgramTheory.Functional.recursion, Aptop.ProgramTheory.Functional.timeFn, Aptop.ProgramTheory.Functional.len_eq, Aptop.ProgramTheory.Functional.timeFn_orElse, Aptop.ProgramTheory.Functional.time_left, Aptop.ProgramTheory.Functional.time_right, Aptop.ProgramTheory.Functional.time_recursion, Aptop.ProgramTheory.Functional.time_recursive_measure, Aptop.ProgramTheory.Functional.FSpec, Aptop.ProgramTheory.Functional.Unsat, Aptop.ProgramTheory.Functional.Sat, Aptop.ProgramTheory.Functional.Det, Aptop.ProgramTheory.Functional.Nondet, Aptop.ProgramTheory.Functional.sat_iff, Aptop.ProgramTheory.Functional.Implementable, Aptop.ProgramTheory.Functional.implementable_iff_ne_null, Aptop.ProgramTheory.Functional.Refines, Aptop.ProgramTheory.Functional.occursIn, Aptop.ProgramTheory.Functional.search₀, Aptop.ProgramTheory.Functional.not_implementable_search₀, Aptop.ProgramTheory.Functional.beyond, Aptop.ProgramTheory.Functional.search, Aptop.ProgramTheory.Functional.implementable_search, Aptop.ProgramTheory.Functional.occursFrom, Aptop.ProgramTheory.Functional.sfBody, Aptop.ProgramTheory.Functional.searchFrom, Aptop.ProgramTheory.Functional.search_apply_eq, Aptop.ProgramTheory.Functional.search_step_refines, Aptop.ProgramTheory.Functional.timeBound, Aptop.ProgramTheory.Functional.onePlus, Aptop.ProgramTheory.Functional.time_top, Aptop.ProgramTheory.Functional.time_step")
"This section presents an alternative: a program is a function from its input
to its output. More generally, a specification is a function from possible
inputs to desired outputs, and programs (as always) are implemented
specifications. We take away $`ok`, assignment, and sequential composition from
our programming notations, and we add functions. To illustrate, we look once
again at the list summation problem (Exercise 174). This time, the
specification is $`\langle L : [*\mathit{rat}] \cdot \Sigma L \rangle`. ... We introduce
variable $`n` to indicate how much of the list has been summed; initially $`n` is
$`0`. $`\Sigma L = \langle n : 0,..\#L{+}1 \cdot \Sigma L\,[n;..\#L] \rangle\ 0` ... the
domain is really composed of two parts that must be treated differently.
$`0,..\#L{+}1 = \square L,\ \#L`. We divide the function into a selective union
$`\langle n : 0,..\#L{+}1 \cdot \Sigma L\,[n;..\#L] \rangle = \langle n : \square L \cdot \Sigma L\,[n;..\#L] \rangle \mid \langle n : \#L \cdot \Sigma L\,[n;..\#L] \rangle`
... $`\langle n : \square L \cdot \Sigma L\,[n;..\#L] \rangle = \langle n : \square L \cdot L\,n + \Sigma L\,[n{+}1;..\#L] \rangle`,
$`\langle n : \#L \cdot \Sigma L\,[n;..\#L] \rangle = \langle n : \#L \cdot 0 \rangle`. The one
remaining problem is solved by recursion.
$`\Sigma L\,[n{+}1;..\#L] = \langle n : 0,..\#L{+}1 \cdot \Sigma L\,[n;..\#L] \rangle\ (n{+}1)`.
In place of the selective union we could have used $`\mathbf{if}\ \mathbf{then}\ \mathbf{else}`;
they are related by the law
$`\langle v : A \cdot x \rangle \mid \langle v : B \cdot y \rangle = \langle v : A, B \cdot \mathbf{if}\ v : A\ \mathbf{then}\ x\ \mathbf{else}\ y \rangle`.
When we are interested in the execution time rather than the result, we replace
the result of each function with its time according to some measure." Both
measures are formalized: charging $`1` for each addition,
$`\#L = \langle n : 0,..\#L{+}1 \cdot \#L{-}n \rangle\ 0`,
$`\langle n : \square L \cdot \#L{-}n \rangle = \langle n : \square L \cdot 1 + \#L{-}n{-}1 \rangle`,
$`\#L{-}n{-}1 = \langle n : 0,..\#L{+}1 \cdot \#L{-}n \rangle\ (n{+}1)`; and the recursive
measure $`\#L{-}n = 1 + \langle n : 0,..\#L{+}1 \cdot \#L{-}n \rangle\ (n{+}1)`.

Section 5.8.0, Function Refinement: "In functional programming, a
nondeterministic specification is a bunch consisting of more than one element.
... Functional specification $`S` is unsatisfiable for domain element $`x`:
$`{\rm c\llap{/}} S\,x < 1`; satisfiable: $`{\rm c\llap{/}} S\,x \geq 1`; deterministic:
$`{\rm c\llap{/}} S\,x \leq 1`; nondeterministic: $`{\rm c\llap{/}} S\,x > 1`; ...
implementable: $`\forall x \cdot \exists y \cdot y : S\,x`. Implementability can be
restated as $`\forall x \cdot S\,x \neq \mathit{null}`. Consider the problem of
searching for an item in a list of integers. Our first attempt at specification
might be $`\langle L : [*\mathit{int}] \cdot \langle x : \mathit{int} \cdot \S n : \square L \cdot L\,n = x \rangle \rangle`
... if $`x` does not occur in $`L`, we are left without any possible result, so
this specification is unimplementable. ...
$`\langle L : [*\mathit{int}] \cdot \langle x : \mathit{int} \cdot \mathbf{if}\ x : L\,(\square L)\ \mathbf{then}\ \S n : \square L \cdot L\,n = x\ \mathbf{else}\ \#L,..\infty \rangle \rangle`
This specification is implementable, and often nondeterministic. ... Functional
specification $`P` (the problem) is refined by functional specification $`S`
(the solution) if and only if $`S : P`. ... “$`P` is refined by $`S`” is written
$`P{::}\,S`." Both linear-search refinements are proved as function inclusions
{uses "function_inclusion"}[]: the first,
$`\ldots {::}\ \langle i : \mathit{nat} \cdot \mathbf{if}\ x : L\,(i,..\#L)\ \mathbf{then}\ \S n : i,..\#L \cdot L\,n = x\ \mathbf{else}\ \#L,..\infty \rangle\ 0`,
as the equality of the two sides the book notes, and the second, the step
$`\mathbf{if}\ i = \#L\ \mathbf{then}\ \#L\ \mathbf{else}\ \mathbf{if}\ x = L\,i\ \mathbf{then}\ i\ \mathbf{else}\ \ldots (i{+}1)`.
The timing, recursive measure: $`0,..\#L{+}1\ {::}\ \langle i \cdot 0,..\#L{-}i{+}1 \rangle\ 0`
and $`0,..\#L{-}i{+}1\ {::}\ \mathbf{if}\ i = \#L\ \mathbf{then}\ 0\ \mathbf{else}\ \mathbf{if}\ x = L\,i\ \mathbf{then}\ 0\ \mathbf{else}\ 1 + \langle i \cdot 0,..\#L{-}i{+}1 \rangle\ (i{+}1)`.

Model notes. Lists are the integer lists of {uses "list_summation"}[] with
integer indices, so the book's rationals are integers, and the intervals are
the bunches $`x,..y` of {uses "bunch_primitives"}[]; $`\#L,..\infty` is the bunch of
integers $`\geq \#L`. The domain split and the selective-union law are proved
for `Fn.orElse` ({uses "selective_union"}[]) with `Fn.ext`; the solution
quantifier $`\S n : \square L \cdot L\,n = x` is the set of such $`n`
({uses "solution_quantifier"}[]). The unimplementability of the first search
specification is witnessed by the empty list, for which no $`x` has a result;
implementability of functional specifications is the analogue of
{uses "specification_implementability"}[]. In the second refinement and the
timing the book writes $`i : \mathit{nat}` and remarks that it "could have been more
precise about the domain of $`i`"; the step refinement is proved on $`\mathit{nat}` and
the timing step on the domain $`0,..\#L{+}1` that the bound $`0,..\#L{-}i{+}1` needs
(for $`i > \#L` the bunch is $`\mathit{null}`). The bunch sum $`1 + B` is the image of
$`B` under $`1 + {\cdot}`. The imperative counterpart is {uses "linear_search"}[].
:::

:::definition "interpreter" (parent := "programming_language_core") (lean := "Aptop.ProgramTheory.Spec.whileRel, Aptop.ProgramTheory.Spec.whileRel_unfold, Aptop.ProgramTheory.Spec.whileRefines_whileRel, Aptop.ProgramTheory.Spec.refines_whileRel, Aptop.ProgramTheory.Spec.whileRel_of_not, Aptop.ProgramTheory.Interpreter.Prog, Aptop.ProgramTheory.Interpreter.LoopFree, Aptop.ProgramTheory.Interpreter.run, Aptop.ProgramTheory.Interpreter.run_zero, Aptop.ProgramTheory.Interpreter.run_ok, Aptop.ProgramTheory.Interpreter.run_assign, Aptop.ProgramTheory.Interpreter.run_seq, Aptop.ProgramTheory.Interpreter.run_cond, Aptop.ProgramTheory.Interpreter.run_whileDo, Aptop.ProgramTheory.Interpreter.run_le, Aptop.ProgramTheory.Interpreter.denote, Aptop.ProgramTheory.Interpreter.denote_ok, Aptop.ProgramTheory.Interpreter.denote_assign, Aptop.ProgramTheory.Interpreter.denote_seq, Aptop.ProgramTheory.Interpreter.denote_cond, Aptop.ProgramTheory.Interpreter.denote_whileDo, Aptop.ProgramTheory.Interpreter.isProgram_denote")
An interpreter for the programming notations. Chapters 4 and 5 give those
notations as specifications — relations between prestate and poststate — and
the while-loop as a refinement notation; nothing in them runs. This node adds
the executable layer: `Interpreter.Prog` is the abstract syntax of $`\mathit{ok}`,
$`x := e`, $`P.\ Q`, $`\mathbf{if}\ b\ \mathbf{then}\ P\ \mathbf{else}\ Q` and
$`\mathbf{while}\ b\ \mathbf{do}\ P\ \mathbf{od}`; `Interpreter.run` executes a
program from a state, returning the final state or, when the fuel is exhausted,
nothing; and `Interpreter.denote` maps the syntax onto exactly the
specifications of {uses "specification_notations"}[] and {uses "assignment_spec"}[],
so that the interpreter interprets this theory and no other. One unit of fuel
is spent per level of the execution tree, which makes `run` structurally
recursive and therefore reducible by the kernel; more fuel never spoils a
successful run (`run_le`).

For the loop a specification is needed where the book has only the refinement
notation of {uses "while_loop"}[]. `Spec.whileRel b R` is the inductively
defined relation of the terminating executions: either $`b` fails and the state
is unchanged, or $`b` holds, $`R` takes one step, and the loop relates the
result to the final state. It is a fixed point of the book's unfolding,
$`\mathbf{while}\ b\ \mathbf{do}\ R\ \mathbf{od} = \mathbf{if}\ b\ \mathbf{then}\ R.\ \mathbf{while}\ b\ \mathbf{do}\ R\ \mathbf{od}\ \mathbf{else}\ \mathit{ok}`,
hence satisfies the while-refinement it is meant to satisfy; and it is the
strongest such solution, so any $`W` proved by the book's while-refinement rule
is refined by it. That last theorem is what makes an execution trustworthy. A
loop-free program denotes a program in the sense of
{uses "program_definition"}[].

Honest deviations. Expressions are semantic — a Lean function of the prestate,
as in {uses "assignment_spec"}[], where the book restricts them to implemented
expressions — so `Prog` is data only up to its embedded expression functions;
the demonstrations below close that gap with a first-order expression syntax of
their own. The loop is the only unbounded construct; the fuel-free account of
running it is the next node. Out of scope this round, and claimed nowhere:
concurrency, the time variable, channels and interaction, variable declaration
and framing, assertions, the full surface syntax of the book, and a
command-line binary outside Lean.
:::

:::theorem "interpreter_soundness" (parent := "programming_language_core") (tags := "programs, interpreter, execution") (effort := "medium") (lean := "Aptop.ProgramTheory.Interpreter.denote_of_run, Aptop.ProgramTheory.Interpreter.exists_run_of_denote, Aptop.ProgramTheory.Interpreter.deterministic_denote, Aptop.ProgramTheory.Interpreter.run_sound, Aptop.ProgramTheory.Interpreter.run_while_sound, Aptop.ProgramTheory.Interpreter.Demo.Vr, Aptop.ProgramTheory.Interpreter.Demo.St, Aptop.ProgramTheory.Interpreter.Demo.Exp, Aptop.ProgramTheory.Interpreter.Demo.Exp.eval, Aptop.ProgramTheory.Interpreter.Demo.Bexp, Aptop.ProgramTheory.Interpreter.Demo.Bexp.eval, Aptop.ProgramTheory.Interpreter.Demo.P, Aptop.ProgramTheory.Interpreter.Demo.set, Aptop.ProgramTheory.Interpreter.Demo.ifThen, Aptop.ProgramTheory.Interpreter.Demo.loop, Aptop.ProgramTheory.Interpreter.Demo.start, Aptop.ProgramTheory.Interpreter.Demo.sumTo, Aptop.ProgramTheory.Interpreter.Demo.sumTo_ten, Aptop.ProgramTheory.Interpreter.Demo.sumTo_twenty, Aptop.ProgramTheory.Interpreter.Demo.sumTo_no_fuel, Aptop.ProgramTheory.Interpreter.Demo.countBody, Aptop.ProgramTheory.Interpreter.Demo.countCond, Aptop.ProgramTheory.Interpreter.Demo.count, Aptop.ProgramTheory.Interpreter.Demo.W, Aptop.ProgramTheory.Interpreter.Demo.countCond_eval, Aptop.ProgramTheory.Interpreter.Demo.whileRefines_W, Aptop.ProgramTheory.Interpreter.Demo.count_sound, Aptop.ProgramTheory.Interpreter.Demo.count_seven")
The interpreter agrees with the theory. Soundness: if a run succeeds, its
result satisfies the denoted specification. Completeness: every behaviour the
denotation allows is achieved by a run with enough fuel. Together they give
determinism of every denoted program — as an executed program must be. The
last two are stated for the deterministic fragment `Interpreter.Det`, every
notation but the choice — the one construct a deterministic interpreter cannot
be complete for, added later in the node on assertions and backtracking. Then
comes the bridge from a development to an execution: if $`W \Leftarrow` the denotation of
$`p` has been proved, then every successful run of $`p` satisfies $`W`
({uses "refinement_laws"}[]), and for a loop developed the book's way
({uses "while_loop"}[]) every terminating run satisfies the specification
proved for it.

The demonstrations run three integer variables $`n`, $`i`, $`s` with a
first-order expression syntax and its evaluator, so the example programs are
data. $`i := 0.\ s := 0.\ \mathbf{while}\ i \neq n\ \mathbf{do}\ i := i+1.\ s := s+i\ \mathbf{od}`
computes $`1 + \ldots + 10 = 55` and $`1 + \ldots + 20 = 210`; with too little
fuel the run reports failure rather than a wrong answer. The counting loop
$`\mathbf{while}\ i \neq n\ \mathbf{do}\ i := i+1.\ s := s+1\ \mathbf{od}` is given
the specification $`i \leq n \Rightarrow s' = s + (n - i)`, proved as a
while-refinement in the book's two cases, and every terminating run of it then
satisfies that specification. The three numerical results are proved by
reduction in the kernel, not merely observed.
:::

:::proof "interpreter_soundness"
Soundness by induction on the fuel and cases on the program; the loop case
builds a step or an exit of the loop relation. Completeness by induction on the
program, with an inner induction on the loop relation for the loop, taking the
maximum of the two fuels at each composition and appealing to monotonicity in
the fuel. Determinism: two behaviours give two successful runs, which agree
when both are given the larger fuel. The counting loop needs the two cases of
Refinement by Cases ({uses "refinement_by_steps_parts_cases"}[]) and the
Substitution Law ({uses "substitution_law"}[]) for the body.
:::

:::theorem "interpreter_partial_correctness" (parent := "programming_language_core") (tags := "programs, interpreter, execution, partial-correctness") (effort := "medium") (lean := "Aptop.ProgramTheory.Spec.whileRel_of_always, Aptop.ProgramTheory.Spec.whileRel_invariant, Aptop.ProgramTheory.Interpreter.Eval, Aptop.ProgramTheory.Interpreter.eval_of_run, Aptop.ProgramTheory.Interpreter.denote_of_eval, Aptop.ProgramTheory.Interpreter.eval_of_denote, Aptop.ProgramTheory.Interpreter.eval_eq_denote, Aptop.ProgramTheory.Interpreter.exists_run_of_eval, Aptop.ProgramTheory.Interpreter.eval_iff_exists_run, Aptop.ProgramTheory.Interpreter.eval_unique, Aptop.ProgramTheory.Interpreter.eval_sound, Aptop.ProgramTheory.Interpreter.eval_while_sound, Aptop.ProgramTheory.Interpreter.eval_while_invariant, Aptop.ProgramTheory.Interpreter.Diverges, Aptop.ProgramTheory.Interpreter.diverges_iff, Aptop.ProgramTheory.Interpreter.diverges_whileDo, Aptop.ProgramTheory.Interpreter.Demo.countBody_preserves, Aptop.ProgramTheory.Interpreter.Demo.count_partial, Aptop.ProgramTheory.Interpreter.Demo.forever_diverges, Aptop.ProgramTheory.Interpreter.Demo.forever_run_none")
Execution without fuel, and partial correctness. The fuel of
{uses "interpreter"}[] is an artefact of Lean's termination checking, not of the
theory: execution is a relation between a program, a prestate and a poststate,
and a nonterminating computation is one that relates its prestate to no
poststate at all. `Interpreter.Eval` is that relation — the big-step operational
semantics of the five notations, with no budget anywhere — and it coincides
exactly with the denotation, so running a program, evaluating it and specifying
it are one relation; a fuelled run is an evaluation, and every evaluation is
reached by some fuel.

What the coincidence buys is partial correctness, and only that: $`\mathsf{Eval}\ p\ \sigma\ \sigma'`
says that $`p` *can* finish in $`\sigma'`, so if $`W \Leftarrow` the denotation of
$`p` has been proved then every terminating execution of $`p` satisfies $`W`,
and nothing is claimed about whether $`p` terminates. The loop invariant rule
is proved in that form: if $`I` holds of the prestate and every iteration
preserves it, then every terminating execution of
$`\mathbf{while}\ b\ \mathbf{do}\ P\ \mathbf{od}` ends in a state satisfying
$`I` in which $`b` is false. Neither fuel nor a variant appears in its statement
or its proof, which is the point: this is the rule of
{uses "while_loop"}[] with the termination obligation dropped. A program that
relates its prestate to no poststate `Diverges`, and the interpreter reports it
honestly, failing for every fuel rather than returning an answer.

The demonstrations develop the counting loop a second way — by the invariant
$`s = i`, with no termination argument, concluding $`s' = n` on every execution
that finishes — and exhibit $`\mathbf{while}\ 0 \le 0\ \mathbf{do}\ \mathit{ok}\ \mathbf{od}`,
proved to diverge from every state. The tie to the least-fixed-point loop of
Section 6.1.1, which describes the nonterminating computations that no account
of runs can, is the node `loop_definition_terminating_runs` in the chapter on
recursion.
:::

:::proof "interpreter_partial_correctness"
That a fuelled run is an evaluation is by induction on the fuel and cases on the
program. That an evaluation satisfies the denotation is by induction on the
evaluation, and the converse by induction on the program with an inner induction
on the loop relation, so the two are equal as relations; the fuelled
characterization then follows from soundness and completeness of
{uses "interpreter_soundness"}[]. The invariant rule is an induction on the loop
relation whose motive is the implication from the invariant, which is why no
termination argument is needed. Divergence and failure for every fuel are each
immediate from the other by the fuelled characterization.
:::

:::theorem "interpreter_scope" (parent := "programming_language_core") (tags := "programs, interpreter, scope, frames") (effort := "medium") (lean := "Aptop.ProgramTheory.Spec.inScope, Aptop.ProgramTheory.Spec.newLocal, Aptop.ProgramTheory.Spec.newLocal_self, Aptop.ProgramTheory.Spec.newLocal_eq, Aptop.ProgramTheory.Spec.newLocal_mono, Aptop.ProgramTheory.Spec.newLocal_refines_newVar, Aptop.ProgramTheory.Interpreter.run_newLocal, Aptop.ProgramTheory.Interpreter.denote_newLocal, Aptop.ProgramTheory.Interpreter.writes, Aptop.ProgramTheory.Interpreter.writes_ok, Aptop.ProgramTheory.Interpreter.writes_assign, Aptop.ProgramTheory.Interpreter.writes_seq, Aptop.ProgramTheory.Interpreter.writes_cond, Aptop.ProgramTheory.Interpreter.writes_whileDo, Aptop.ProgramTheory.Interpreter.writes_newLocal, Aptop.ProgramTheory.Interpreter.unchanged_of_eval, Aptop.ProgramTheory.Interpreter.frame_denote, Aptop.ProgramTheory.Interpreter.refines_frame_denote, Aptop.ProgramTheory.Interpreter.denote_newLocal_eq, Aptop.ProgramTheory.Interpreter.refines_newVar_denote, Aptop.ProgramTheory.Interpreter.eval_newLocal_self, Aptop.ProgramTheory.Interpreter.Demo.declare, Aptop.ProgramTheory.Interpreter.Demo.withLocal, Aptop.ProgramTheory.Interpreter.Demo.withLocal_run, Aptop.ProgramTheory.Interpreter.Demo.withLocal_no_leak, Aptop.ProgramTheory.Interpreter.Demo.writes_withLocal, Aptop.ProgramTheory.Interpreter.Demo.frame_withLocal")
Scope, executably. The frame of {uses "variable_suspension"}[] says what a
computation does *not* do, and the declaration of
{uses "variable_declaration"}[] puts the local variable beside the nonlocal
state. Neither runs as it stands, and this node makes both part of the syntax
that {uses "interpreter"}[] executes.

The frame is discharged statically. `Interpreter.writes` reads a program's write
set off its syntax — a declaration hiding its own variable — and no terminating
execution touches a variable outside it. Hence for
$`\mathsf{writes}\ p \subseteq xs` the framed specification and the denotation
are the same relation, $`\mathbf{frame}\ xs \cdot p = p`, so a framed
specification is implemented by a syntactic check on the program rather than an
argument about its behaviour.

The declaration borrows a slot. A machine with one flat state has no room beside
it, so `Prog.newLocal` runs the body with the state slot named $`x` holding the
initial value and puts back what the slot held before. That this is the book's
notation and not a new one is the content of `Spec.newLocal_eq`: the flat-state
declaration is exactly $`\mathbf{new}\ x : \mathit{Val} := e \cdot P` on the pair
state, framed so that the borrowed slot is restored. Since a machine must choose
the local's initial value where the book leaves it arbitrary, what is executed
*refines* $`\mathbf{new}\ x : \mathit{Val} \cdot P` — the honest direction, and the
one a development needs. The fuelled run, the fuel-free evaluation of
{uses "interpreter_partial_correctness"}[] and the denotation stay in lockstep
for the new construct, soundness, completeness and determinism included, because
the declaration that is executed is the initializing one.

The demonstration declares $`\mathbf{new}\ i : \mathit{int} := 5 \cdot s := s + i`: the
kernel runs it, $`i` is proved unchanged and $`s` increased by 5 from any
prestate, and the write set of the whole declaration is $`s` alone.

What remains. Whether a declaration is a *program* in the sense of
{uses "program_definition"}[] is not claimed: restoring a borrowed slot is not
expressible in the four notations, so the loop-free predicate has no case for it.
Arrays and assertions are still specifications only, not program syntax, and
there is no command-line binary outside Lean.
:::

:::proof "interpreter_scope"
That the flat-state declaration is the framed initializing declaration is a
two-way calculation on `Function.update`: forwards, the final value of the local
is the slot's value before it is restored; backwards, the frame condition says
the slot already holds what it must be restored to. The write-set theorem is one
induction on the evaluation relation, with the declaration case splitting on
whether the variable is the declared one. The frame equation follows, since
refinement in the other direction is the first conjunct of the frame. Run,
evaluation and denotation extend to the new construct exactly as the other four
notations do ({uses "interpreter_soundness"}[]), the fuel case mapping over the
restore.
:::

:::theorem "interpreter_arrays" (parent := "programming_language_core") (tags := "programs, interpreter, arrays, hehner-5.1.0") (effort := "medium") (lean := "Aptop.ProgramTheory.Spec.assignAt, Aptop.ProgramTheory.Spec.assignAt_const, Aptop.ProgramTheory.Spec.assignAt_seq, Aptop.ProgramTheory.Spec.assignArr, Aptop.ProgramTheory.Spec.assignArr_eq_assignAt, Aptop.ProgramTheory.Arrays.assignElem_iff_assignArr, Aptop.ProgramTheory.Interpreter.run_assignAt, Aptop.ProgramTheory.Interpreter.denote_assignAt, Aptop.ProgramTheory.Interpreter.writes_assignAt, Aptop.ProgramTheory.Interpreter.denote_assignAt_const, Aptop.ProgramTheory.Interpreter.denote_assignAt_arr, Aptop.ProgramTheory.Interpreter.writes_assignAt_arr, Aptop.ProgramTheory.Interpreter.ArrayDemo.AVr, Aptop.ProgramTheory.Interpreter.ArrayDemo.ASt, Aptop.ProgramTheory.Interpreter.ArrayDemo.a_injective, Aptop.ProgramTheory.Interpreter.ArrayDemo.setElem, Aptop.ProgramTheory.Interpreter.ArrayDemo.denote_setElem, Aptop.ProgramTheory.Interpreter.ArrayDemo.zero, Aptop.ProgramTheory.Interpreter.ArrayDemo.ex₁, Aptop.ProgramTheory.Interpreter.ArrayDemo.ex₁_run, Aptop.ProgramTheory.Interpreter.ArrayDemo.ex₁_naive, Aptop.ProgramTheory.Interpreter.ArrayDemo.ex₂, Aptop.ProgramTheory.Interpreter.ArrayDemo.ex₂_result, Aptop.ProgramTheory.Interpreter.ArrayDemo.ex₂_run, Aptop.ProgramTheory.Interpreter.ArrayDemo.writes_ex₁, Aptop.ProgramTheory.Interpreter.ArrayDemo.frame_ex₁")
Array element assignment, executed. The lesson of {uses "data_structures"}[] is
that $`A\,i := e` does not have a name on its left that the syntax fixes: it
writes the slot that $`i` names in the *prestate*, which is why substituting
into the syntax goes wrong. `Prog.assignAt` is precisely that construct —
assignment to a computed name — and `Spec.assignAt_seq` is the substitution that
does work, the book's rule "change $`A\,i := e` to $`A := i \to e \mid A` before
applying any programming theory". The assignment of {uses "assignment_spec"}[],
whose name is fixed and for which the Substitution Law is sound, is the special
case with a constant name.

An array reaches a flat state as the family of slots it indexes: "in program
theory, an array is a list variable", and a list variable on a state that maps
names to values is the family $`a\,0, a\,1, \ldots`. `Spec.assignArr` is the
book's $`A'i = e \land (\forall j \cdot j \neq i \Rightarrow A'j = A\,j) \land x' = x \land \ldots`
read that way, and it is assignment to the computed slot as soon as distinct
indices name distinct slots — the flat-state form of
$`A\,i := e = A := i \to e \mid A`. Nothing is duplicated: the new reading is
proved to be the book's element assignment on the array component of the record
state of {uses "data_structures"}[], with the scalar variables framed. Run,
evaluation and denotation extend to the new construct as the other notations do,
and the frame machinery of {uses "interpreter_scope"}[] covers it unchanged,
since the write set of an element assignment is the range of its computed name.

The demonstration runs the book's own two examples.
$`A\,2 := 3.\ i := 2.\ A\,i := 4` ends with $`i = 2` and $`A\,2 = 4`, so the
example's final test $`A\,i = A\,2` holds — where the Substitution Law had
claimed $`4 = A\,2` after $`A\,2 := 3`, which the run refutes. And
$`A\,2 := 2.\ A(A\,2) := 3` ends with $`A\,2 = 3` from any prestate, so the final
test $`A\,2 = 2` fails and the program is $`\bot` — where the Substitution Law
had left $`A\,2 := 2`. The three numerical facts are reductions in the kernel,
and the second example is also proved for every prestate, not only the one that
is run.

What remains. An array is the family of slots it indexes, not one variable
holding a list, because a flat state has no room for a list value; the two
readings are related but not identified. Two-dimensional arrays and records get
no syntax of their own — on this encoding they are the same construct with a
different index type, which is said rather than proved. Assertions are still
specifications only, not program syntax, and there is no command-line binary
outside Lean.
:::

:::proof "interpreter_arrays"
The flat-state element assignment is assignment to the computed slot by
extensionality on the poststate, splitting a variable into the indexed slot,
another slot of the array, and a variable outside it; injectivity of the family
is needed only for the second. The bridge to the record state is unfolding on
both sides, the clause about variables outside the array being vacuous when the
array is the whole state. Run, evaluation and denotation extend as for
{uses "interpreter_soundness"}[], the new case being as immediate as the
assignment case since the computed name is a function of the prestate. The
executed examples are reductions in the kernel; the general form of the second
unfolds the two assignments in sequence.
:::

:::theorem "interpreter_assertions" (parent := "programming_language_core") (tags := "programs, interpreter, assertions, backtracking, hehner-5.4") (effort := "medium") (lean := "Aptop.ProgramTheory.Assertions.assert_finite, Aptop.ProgramTheory.Interpreter.Det, Aptop.ProgramTheory.Interpreter.run_ensure, Aptop.ProgramTheory.Interpreter.run_or, Aptop.ProgramTheory.Interpreter.denote_ensure, Aptop.ProgramTheory.Interpreter.denote_or, Aptop.ProgramTheory.Interpreter.writes_ensure, Aptop.ProgramTheory.Interpreter.writes_or, Aptop.ProgramTheory.Interpreter.denote_assert_eq_ensure, Aptop.ProgramTheory.Interpreter.refines_denote_or_left, Aptop.ProgramTheory.Interpreter.runAll, Aptop.ProgramTheory.Interpreter.runAll_le, Aptop.ProgramTheory.Interpreter.eval_of_mem_runAll, Aptop.ProgramTheory.Interpreter.exists_mem_runAll_of_eval, Aptop.ProgramTheory.Interpreter.mem_runAll_iff_eval, Aptop.ProgramTheory.Interpreter.mem_runAll_iff_denote, Aptop.ProgramTheory.Interpreter.run_eq_none_of_diverges, Aptop.ProgramTheory.Interpreter.Demo.isOne, Aptop.ProgramTheory.Interpreter.Demo.isOne_eval, Aptop.ProgramTheory.Interpreter.Demo.choice, Aptop.ProgramTheory.Interpreter.Demo.backtrack, Aptop.ProgramTheory.Interpreter.Demo.denote_backtrack, Aptop.ProgramTheory.Interpreter.Demo.runAll_backtrack, Aptop.ProgramTheory.Interpreter.Demo.run_backtrack, Aptop.ProgramTheory.Interpreter.Demo.not_det_backtrack, Aptop.ProgramTheory.Interpreter.Demo.det_count, Aptop.ProgramTheory.Interpreter.Demo.eval_backtrack")
Assertions and the choice, executed. `Prog.ensure b` succeeds without changing
anything when $`b` holds and has no poststate when it does not — the reading of
{uses "backtracking"}[] that "when $`b` is false, ... this is unimplementable",
now as something a machine does. An assertion is the same program: the
else-branch of {uses "assertions"}[] prints a message and waits until
$`\infty`, and a machine with no clock and no screen cannot tell that from
producing nothing. The identification is proved rather than assumed: from a
state at finite time, the behaviours of $`\mathbf{assert}\ b` that end in finite
time are exactly $`\mathbf{ensure}\ b`, so the whole difference between them —
that an assertion is implementable, by waiting forever, and an $`\mathbf{ensure}`
is not — lives in the time variable this state has not got.

`Prog.or` is the choice, whose point is that an implementation "must choose the
right one to satisfy a later binary expression". It is the one construct a
deterministic interpreter cannot be complete for, and the node says so in the
statements: completeness and determinism now hold on the *deterministic
fragment*, every notation but the choice. The fuelled interpreter resolves a
choice by taking the left branch — the book's "normally this choice is made as a
refinement" — which is sound and cannot backtrack.

Backtracking is therefore given its own interpreter. `runAll` returns every
poststate reachable within the fuel: a choice branches, an $`\mathbf{ensure}`
filters, and more fuel never loses a result. It is sound and complete for the
whole language, choice included — the states it finds are exactly the executions
of {uses "interpreter_partial_correctness"}[], hence exactly the denotation.
The demonstration is the book's own example
$`s := 0\ \mathbf{or}\ s := 1.\ \mathbf{ensure}\ s = 1 = s := 1`: proved from the
laws of {uses "backtracking"}[], found by the search (one poststate, with
$`s = 1`, computed in the kernel), missed by the deterministic interpreter, and
proved to hold of every execution from every prestate.

What remains. An assertion and an $`\mathbf{ensure}` are the same program *here*,
which is honest only because this state has no time variable and no output
channel; the book distinguishes them, and the node `interpreter_time` gives the
same syntax a clock and tells them apart — and proves that what this node does is
exactly what an observer without a clock sees. The error message of a failed
assertion is not modelled. Nothing in the interpreter yet reaches concurrency or
channels.
:::

:::proof "interpreter_assertions"
The finite-time identification is the two cases of the assertion: when $`b`
holds it is $`\mathit{ok}`, and when it fails the final time is $`\infty`, which
the finiteness hypothesis excludes. Run, evaluation and denotation extend to both
new constructs as the other notations do ({uses "interpreter_soundness"}[]), the
choice case going to the left branch. Soundness and completeness of the search
are two inductions — on the fuel with cases on the program, and on the evaluation
— with list membership distributing over the concatenation of a choice and the
flat map of a composition, and the maximum of two fuels at each composition,
appealing to monotonicity in the fuel. The example follows from the law
$`(P \lor Q).\ \mathbf{ensure}\ b = (P.\ \mathbf{ensure}\ b) \lor (Q.\ \mathbf{ensure}\ b)`
of {uses "backtracking"}[]; the computed results are reductions in the kernel.
:::

:::theorem "interpreter_cli" (parent := "programming_language_core") (tags := "programs, interpreter, syntax, cli") (effort := "medium") (lean := "Aptop.ProgramTheory.Interpreter.Demo.Tok, Aptop.ProgramTheory.Interpreter.Demo.Tok.render, Aptop.ProgramTheory.Interpreter.Demo.Toks, Aptop.ProgramTheory.Interpreter.Demo.tokenize, Aptop.ProgramTheory.Interpreter.Demo.parseExp, Aptop.ProgramTheory.Interpreter.Demo.parseExpTail, Aptop.ProgramTheory.Interpreter.Demo.parseTerm, Aptop.ProgramTheory.Interpreter.Demo.parseTermTail, Aptop.ProgramTheory.Interpreter.Demo.parseFactor, Aptop.ProgramTheory.Interpreter.Demo.parseCond, Aptop.ProgramTheory.Interpreter.Demo.parseCondTail, Aptop.ProgramTheory.Interpreter.Demo.parseRel, Aptop.ProgramTheory.Interpreter.Demo.parseProg, Aptop.ProgramTheory.Interpreter.Demo.parseChoice, Aptop.ProgramTheory.Interpreter.Demo.parseStmt, Aptop.ProgramTheory.Interpreter.Demo.parseToks, Aptop.ProgramTheory.Interpreter.Demo.parseProgram, Aptop.ProgramTheory.Interpreter.Demo.sumToSrc, Aptop.ProgramTheory.Interpreter.Demo.sumToToks, Aptop.ProgramTheory.Interpreter.Demo.parseToks_sumTo, Aptop.ProgramTheory.Interpreter.Demo.countSrc, Aptop.ProgramTheory.Interpreter.Demo.countToks, Aptop.ProgramTheory.Interpreter.Demo.parseToks_count, Aptop.ProgramTheory.Interpreter.Demo.backtrackSrc, Aptop.ProgramTheory.Interpreter.Demo.backtrackToks, Aptop.ProgramTheory.Interpreter.Demo.parseToks_backtrack, Aptop.ProgramTheory.Interpreter.Demo.withLocalSrc, Aptop.ProgramTheory.Interpreter.Demo.withLocalToks, Aptop.ProgramTheory.Interpreter.Demo.parseToks_withLocal, Aptop.ProgramTheory.Interpreter.Demo.selfTests, Aptop.ProgramTheory.Interpreter.Demo.selfTests_tokenize, Aptop.ProgramTheory.Interpreter.Demo.state, Aptop.ProgramTheory.Interpreter.Demo.state_zero_zero, Aptop.ProgramTheory.Interpreter.Demo.renderState")
A concrete syntax, and programs run from a shell. Everything the interpreter of
{uses "interpreter"}[] executes has so far been written in Lean. This node adds
the layer that was missing for it to be used as an interpreter: a tokenizer and a
recursive-descent parser from text into the *same* abstract syntax, so a parsed
program is executed by the same `run` and `runAll` and means the same
specification. No semantics is added.

The grammar is the book's where it can be. Sequential composition is written
$`.` and binds loosest, so $`s := 0\ \mathbf{or}\ s := 1.\ \mathbf{ensure}\ s = 1`
is the choice followed by the $`\mathbf{ensure}`, as
{uses "interpreter_assertions"}[] reads it. Assignment, $`\mathbf{if}`,
$`\mathbf{while}`, the local declaration, $`\mathbf{ensure}`,
$`\mathbf{assert}` and the choice all have surface forms. Parsing is total:
tokenizer and parser are structurally recursive on a fuel budget read off the
input, and every failure is a message rather than a partial function.

What ties the binary to the development is four theorems: the parser turns the
tokens of each demonstration program into *that very Lean term* — the summation,
the counting loop with its proved specification, the backtracking example and the
local declaration that does not leak. So what runs from the command line is what
the theorems of {uses "interpreter_soundness"}[] and
{uses "interpreter_scope"}[] are about, not a lookalike.

The theorems are stated of the token lists, and the kernel checks that the
tokenizer takes each demonstration's source text to its list
(`Demo.selfTests_tokenize`). So they are theorems about the text the binary
reads. This is
the surface syntax of the demonstrations, not of the book: three integer
variables of fixed names, no array syntax (the array demonstration has its own
variable type), no declarations of new names, and no output. Nothing here reaches
concurrency, the time variable, or channels.
:::

:::proof "interpreter_cli"
Each parsing function recurses on a fuel argument, which makes the definitions
structural and therefore cheap for the kernel to reduce; that is what lets the
agreement with the demonstration programs be a theorem closed by reflexivity
rather than a test. The digits of a numeral are folded by hand instead of through
the string library for the same reason. The four agreements are then reflexivity
on closed terms.
:::

:::theorem "interpreter_time" (parent := "programming_language_core") (tags := "programs, interpreter, time, assertions, hehner-4.2") (effort := "large") (lean := "Aptop.ProgramTheory.Interpreter.run_tick, Aptop.ProgramTheory.Interpreter.run_assert, Aptop.ProgramTheory.Interpreter.denote_tick, Aptop.ProgramTheory.Interpreter.denote_assert, Aptop.ProgramTheory.Interpreter.runAll_tick, Aptop.ProgramTheory.Interpreter.runAll_assert, Aptop.ProgramTheory.Interpreter.writes_tick, Aptop.ProgramTheory.Interpreter.writes_assert, Aptop.ProgramTheory.Interpreter.Timed.TState, Aptop.ProgramTheory.Interpreter.Timed.denoteT, Aptop.ProgramTheory.Interpreter.Timed.time_le_of_denoteT, Aptop.ProgramTheory.Interpreter.Timed.time_top_of_denoteT, Aptop.ProgramTheory.Interpreter.Timed.time_ne_top_of_denoteT, Aptop.ProgramTheory.Interpreter.Timed.runT, Aptop.ProgramTheory.Interpreter.Timed.runT_le, Aptop.ProgramTheory.Interpreter.Timed.denoteT_of_runT, Aptop.ProgramTheory.Interpreter.Timed.exists_runT_of_denoteT, Aptop.ProgramTheory.Interpreter.Timed.EvalT, Aptop.ProgramTheory.Interpreter.Timed.evalT_iff_denoteT, Aptop.ProgramTheory.Interpreter.Timed.runAllT, Aptop.ProgramTheory.Interpreter.Timed.runAllT_le, Aptop.ProgramTheory.Interpreter.Timed.evalT_of_mem_runAllT, Aptop.ProgramTheory.Interpreter.Timed.exists_mem_runAllT_of_evalT, Aptop.ProgramTheory.Interpreter.Timed.mem_runAllT_iff_denoteT, Aptop.ProgramTheory.Interpreter.Timed.denote_iff_denoteT, Aptop.ProgramTheory.Interpreter.Timed.runT_assert_of_not, Aptop.ProgramTheory.Interpreter.Timed.runT_ensure_of_not, Aptop.ProgramTheory.Interpreter.Timed.implementableT_assert, Aptop.ProgramTheory.Interpreter.Timed.not_implementable_ensure, Aptop.ProgramTheory.Interpreter.Timed.refines_assertSpec, Aptop.ProgramTheory.Interpreter.Timed.denoteT_whileDo_unfold, Aptop.ProgramTheory.Interpreter.Timed.denoteT_whileDo_tick, Aptop.ProgramTheory.Interpreter.Timed.time_le_of_whileDo, Aptop.ProgramTheory.Interpreter.Timed.renderTime, Aptop.ProgramTheory.Interpreter.Timed.Demonstration.timedCount, Aptop.ProgramTheory.Interpreter.Timed.Demonstration.timedCount_seven, Aptop.ProgramTheory.Interpreter.Timed.Demonstration.assert_false_run, Aptop.ProgramTheory.Interpreter.Timed.Demonstration.ensure_false_run, Aptop.ProgramTheory.Interpreter.Timed.Demonstration.assert_ne_ensure, Aptop.ProgramTheory.Interpreter.Timed.Demonstration.backtrack_runAllT, Aptop.ProgramTheory.Interpreter.Timed.Demonstration.quickOrSlow_runAllT")
A clock in the interpreter. Two of the notations are invisible to the state of
{uses "interpreter"}[]: $`t := t+1` does nothing observable, and
$`\mathbf{assert}\ b` cannot be told from $`\mathbf{ensure}\ b`, because what
separates them — a false assertion prints a message and waits until $`\infty`,
which is implementable, where a false $`\mathbf{ensure}` is not implementable at
all — is a statement about time. Both are now program syntax, and this node
gives that syntax a state carrying a time variable, as
{uses "time_variable"}[] does for specifications.

Time is not charged automatically. The programmer advances it with `tick`, as
the book writes $`t := t+1`, so a loop takes time exactly when its body ticks;
nothing here claims a cost model for the other notations. `denoteT` is the timed
specification of a program, `runT` its fuelled interpreter — sound always,
complete on the deterministic fragment — `runAllT` its searching interpreter,
which keeps both branches of a choice and so is sound and complete for every
program, and `EvalT` the fuel-free execution relation, equal to `denoteT` as in
{uses "interpreter_partial_correctness"}[]. Two facts hold of every program:
time does not decrease, which is the base axiom of {uses "loop_definition"}[]
holding here of the whole language, and $`\infty` is absorbing — after a
computation that never finished, nothing finishes.

The theorem the node exists for is that the untimed interpreter is this one with
the clock forgotten: from a state at finite time, the behaviours the untimed
interpreter has are exactly the timed behaviours that end in finite time. So the
earlier development is not a rival account of the same programs, and the
identification it makes of $`\mathbf{assert}` with $`\mathbf{ensure}` is exactly
right for an observer without a clock. That is
{uses "assertions"}[]'s finite-time reading of a single assertion, proved of
every program.

With the clock the two part company, closing the gap left by
{uses "interpreter_assertions"}[]: a false assertion is satisfied by waiting
forever, so its run succeeds and ends at $`t = \infty`, while a false
$`\mathbf{ensure}` has no poststate and no run at any fuel. The demonstration
shows both, and a counting loop whose body ticks ending at $`t = 7` after seven
iterations, computed in the kernel. With the search, the backtracking example
finds its one poststate at the time it started, and `tick or (tick. tick)` is
reported at both of its times. The command line runs timed programs with
`--timed`, and searches on the clock with `--timed --all`.

What remains. The memory of a false assertion is left as it was, where the book
says nothing about the memory variables, so what is implemented refines the
book's assertion rather than equalling it; the error message is still not
modelled. The loop whose body ends in `tick` has exactly the body
$`P.\ t := t+1` of the axioms of {uses "loop_definition"}[] and satisfies the
first of them, but those axioms are stated over the concrete state of that node;
generalizing them to an arbitrary clocked state, and so restating the
terminating-runs bridge over programs, is left. Concurrency and channels are
untouched.
:::

:::proof "interpreter_time"
Time not decreasing is an induction on the program with an inner induction on
the loop relation; that $`\infty` is absorbing follows from it, since
$`\infty \le t'` forces $`t' = \infty`. Run, evaluation and denotation agree as
in {uses "interpreter_soundness"}[], the clock being threaded through unchanged.
The projection theorem is an induction on the program: each direction of the loop
case is an induction on the loop relation, the forward one building a timed run
from an untimed one with the time at each entry, the backward one using that time
does not decrease to know each intermediate time is finite. The assertion case is
where the two sides differ: a failed assertion has a timed behaviour, but only at
$`t = \infty`, which the finiteness condition excludes — and that is exactly the
untimed reading, where it has no behaviour at all.
:::

:::theorem "interpreter_language" (parent := "programming_language_core") (tags := "programs, interpreter, syntax, arrays, cli, hehner-5.1.0") (effort := "large") (lean := "Aptop.ProgramTheory.Interpreter.Lang.Value, Aptop.ProgramTheory.Interpreter.Lang.Value.decEq, Aptop.ProgramTheory.Interpreter.Lang.Value.index, Aptop.ProgramTheory.Interpreter.Lang.Value.update, Aptop.ProgramTheory.Interpreter.Lang.Value.update_single, Aptop.ProgramTheory.Interpreter.Lang.Value.floorLog_int, Aptop.ProgramTheory.Interpreter.Lang.UnOp.apply, Aptop.ProgramTheory.Interpreter.Lang.BinOp.apply, Aptop.ProgramTheory.Interpreter.Lang.Exp, Aptop.ProgramTheory.Interpreter.Lang.Exp.eval, Aptop.ProgramTheory.Interpreter.Lang.assignIdx, Aptop.ProgramTheory.Interpreter.Lang.assignIdx_nil, Aptop.ProgramTheory.Interpreter.Lang.getElem?_set_ite, Aptop.ProgramTheory.Interpreter.Lang.denote_assignIdx_iff, Aptop.ProgramTheory.Interpreter.Lang.denote_assignIdx_seq, Aptop.ProgramTheory.Interpreter.Lang.Demo.arrayExample₁_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.arrayExample₁_test, Aptop.ProgramTheory.Interpreter.Lang.Demo.arrayExample₂_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.twoDim_run, Aptop.ProgramTheory.Interpreter.Lang.tokenize, Aptop.ProgramTheory.Interpreter.Lang.parseProg, Aptop.ProgramTheory.Interpreter.Lang.parseExp, Aptop.ProgramTheory.Interpreter.Lang.parseToksWith, Aptop.ProgramTheory.Interpreter.Lang.parseProgramWith, Aptop.ProgramTheory.Interpreter.Lang.renderState, Aptop.ProgramTheory.Interpreter.Lang.Demo.parse_sumTo, Aptop.ProgramTheory.Interpreter.Lang.Demo.sumTo_ten, Aptop.ProgramTheory.Interpreter.Lang.Demo.parse_backtrack, Aptop.ProgramTheory.Interpreter.Lang.Demo.backtrack_runAll, Aptop.ProgramTheory.Interpreter.Lang.Demo.backtrack_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.arrays_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.big_ops, Aptop.ProgramTheory.Interpreter.Lang.Demo.lt_neg_tokens, Aptop.ProgramTheory.Interpreter.Lang.Demo.fastExp_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.selfTests_tokenize")
The interpreter's own language. The syntax of {uses "interpreter_cli"}[] ran the
demonstrations over three integer variables with fixed names; this is the
language the command line now runs. Programs are still the core syntax of
{uses "interpreter"}[], with variables numbered and values that are
rationals, binaries or lists, so every theorem of {uses "interpreter_soundness"}[],
{uses "interpreter_partial_correctness"}[] and {uses "interpreter_time"}[] applies
to a parsed program unchanged. The parser keeps a table from numbers to the names
written in the source. Numbers, not strings, are the variables because the kernel
compares them instantly, which keeps the demonstrations proofs by reduction.

Expressions have the book's operators: arithmetic with floor $`\mathrm{div}` and
$`\mathrm{mod}`, comparisons, $`\lnot`, $`\land`, $`\lor`, $`\Rightarrow`,
list literals $`[a; b; c]`, catenation $`+`, length $`\#`, indexing by
juxtaposition, and $`\mathbf{if}` in expressions. Rationals are exact: `1.5` is
$`3/2`, and $`1/3` is $`1/3`. A quotient that is a whole number is that integer, so
$`y := y/2` for an even $`y` leaves an integer, and equal numbers are equal values.
Division by $`0` gives $`0`.
$`\log x` is the binary logarithm. It may be irrational, so it is kept as an IEEE 754
single-precision number, the 32 bits of a `Float32`, and arithmetic with such a number
is rounded too. $`a \le b` is then $`\lnot(b < a)`, which differs from IEEE 754 only
for NaN. On b4 every number that is not an integer is kept so.
$`\mathit{floor}\ x` rounds down to an integer; $`\mathit{floor}\ (\log x)` is computed
on whole numbers, so it is exact, and on an integer it is `Nat.log 2`
(`Value.floorLog_int`). $`\mathbf{if}\ a/b\ \mathbf{then}` is the
probabilistic choice, as before.

The book writes $`=`, $`\Rightarrow` and $`\Leftarrow` at two precedences: small,
binding tighter than $`\land` and $`\lor`, and large, below every other operator,
so that $`a \land b = b \land a` can be read as an equation between two
conjunctions. Both are here. The small ones are `=`, `->` (or `⇒`, `=>`) and `<-`
(or `<==`); the large ones are `==`, `-->` and `<--` (or `≡`, `⟹`, `⟸`). So
$`b := \top \land \bot == \bot \land \top` assigns $`\top`, where with the small
`=` it would compare $`\bot` with $`\bot`, and $`\bot <-- \top` is
$`\top \Rightarrow \bot`. Both kinds of arrow are right-associative, and the large
operators group to the left. The glyph `⇐` stays the refinement arrow of a named
specification. Since `<-` is one token, a `<-` written right before a digit is
read as `<` and then `-`: `x<-1` is $`x < -1`, and `x <- 1` is $`x \Leftarrow 1`.

Arrays are what {uses "data_structures"}[] says they are: "in program theory, an
array is a list variable, and array element assignment assigns the list variable
to a new list that is like the old list but differs in one item". So there is no
array construct. $`A\,i := e` is *defined* as the book's rewriting
$`A := i \to e \mid A`, and it is proved to be the book's definition
$`A'i = e \land (\forall j \cdot j \neq i \Rightarrow A'j = A\,j) \land x' = x \land \ldots`
for an index inside the list, item by item. Written this way the Substitution Law
is sound for it. A two-dimensional $`A\,i\,j := e` is the same construct with a
path. This closes the gap {uses "interpreter_arrays"}[] recorded, where an array
had to be a family of slots because a flat state had no room for a list value.

The demonstrations are reductions in the kernel. The summation from a source
given on the command line ends at $`55`. The backtracking example is found by the
search and missed by the deterministic run. The book's two array examples end as
the book says they should, the first read from source text: after
$`A\,2 := 3.\ i := 2.\ A\,i := 4`, the test $`A\,i = A\,2` is $`\top`.

`MISSING.md` sets the book's precedence table (Section 11.6) beside this
parser's levels and Ampheck's. They differ in a few places. The book's $`=`,
$`\Rightarrow` and large operators are continuing ($`a = b = c` means
$`a = b \land b = c`), where this parser takes one comparison and groups the
arrows. The glyph $`\lnot` binds tightest here, and the word $`\mathbf{not}` takes
the book's level. And $`\|` binds tighter than $`.`, where the book puts both on
one level.

Honest scope. The language is untyped: each operator reads its operands at the
kind it expects, so an ill-typed expression has a value rather than an error, and
where the book leaves a value undefined — division by zero, an index outside the
list — a fixed one is chosen. The book's types, bunches, sets, strings and
records are not here, and of its reals only the rationals are exact: a logarithm is a
single-precision number. As before, the parser theorems are stated of token lists;
the kernel checks that the tokenizer takes each demonstration's source text,
programs and networks, to its list (`Lang.Demo.selfTests_tokenize`). The
tokenizer is checked on these texts, not proved for every text.
:::

:::proof "interpreter_language"
Equality of values, which are a nested inductive type, is decided by a mutual
recursion that the kernel reduces. The element-assignment theorem unfolds the
assignment to a single `List.set` of the list variable, and then compares lists
by their items. The Substitution Law form is unfolding. The demonstrations are
reflexivity, or `decide` evaluated by the kernel where the elaborator's own
reduction is too slow.
:::

:::theorem "interpreter_recursion" (parent := "programming_language_core") (tags := "programs, interpreter, recursion, refinement, exit-loop, for-loop, hehner-4.1.1, hehner-5.2.1, hehner-5.2.3") (effort := "large") (lean := "Aptop.ProgramTheory.Interpreter.Prog, Aptop.ProgramTheory.Interpreter.Defs, Aptop.ProgramTheory.Interpreter.DetDefs, Aptop.ProgramTheory.Interpreter.Eval, Aptop.ProgramTheory.Interpreter.run_call, Aptop.ProgramTheory.Interpreter.runAll_call, Aptop.ProgramTheory.Interpreter.denote_call, Aptop.ProgramTheory.Interpreter.writes_call, Aptop.ProgramTheory.Interpreter.exists_run_of_eval, Aptop.ProgramTheory.Interpreter.denoteWith, Aptop.ProgramTheory.Interpreter.denote_eq_denoteWith, Aptop.ProgramTheory.Interpreter.denote_call_eq, Aptop.ProgramTheory.Interpreter.refines_denote_call, Aptop.ProgramTheory.Interpreter.run_call_sound, Aptop.ProgramTheory.Interpreter.CallFree, Aptop.ProgramTheory.Interpreter.denoteWith_callFree, Aptop.ProgramTheory.Interpreter.refines_exitLoop, Aptop.ProgramTheory.Interpreter.Timed.EvalT, Aptop.ProgramTheory.Interpreter.Timed.denoteT_call, Aptop.ProgramTheory.Interpreter.Timed.runT_call, Aptop.ProgramTheory.Interpreter.Timed.runAllT_call, Aptop.ProgramTheory.Interpreter.Timed.time_le_of_evalT, Aptop.ProgramTheory.Interpreter.Timed.exists_runT_of_evalT, Aptop.ProgramTheory.Interpreter.Timed.evalT_of_eval, Aptop.ProgramTheory.Interpreter.Timed.eval_of_evalT, Aptop.ProgramTheory.Interpreter.Lang.assigns, Aptop.ProgramTheory.Interpreter.Lang.Program, Aptop.ProgramTheory.Interpreter.Lang.Program.body, Aptop.ProgramTheory.Interpreter.Lang.Program.env, Aptop.ProgramTheory.Interpreter.Lang.Program.run, Aptop.ProgramTheory.Interpreter.Lang.Program.runAll, Aptop.ProgramTheory.Interpreter.Lang.Program.runT, Aptop.ProgramTheory.Interpreter.Lang.Program.runAllT, Aptop.ProgramTheory.Interpreter.Lang.Raw, Aptop.ProgramTheory.Interpreter.Lang.compile, Aptop.ProgramTheory.Interpreter.Lang.parseBody, Aptop.ProgramTheory.Interpreter.Lang.parseItem, Aptop.ProgramTheory.Interpreter.Lang.parseFile, Aptop.ProgramTheory.Interpreter.Lang.scanDefs, Aptop.ProgramTheory.Interpreter.Lang.Demo.listSum_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.parse_exitLoop, Aptop.ProgramTheory.Interpreter.Lang.Demo.exitLoop_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.exitLoop_run_above, Aptop.ProgramTheory.Interpreter.Lang.Demo.deepExit_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.forLoop_run, Aptop.ProgramTheory.Interpreter.Lang.scanParams, Aptop.ProgramTheory.Interpreter.Lang.internParams, Aptop.ProgramTheory.Interpreter.Lang.declareAll, Aptop.ProgramTheory.Interpreter.Lang.callWith, Aptop.ProgramTheory.Interpreter.Lang.assignAll, Aptop.ProgramTheory.Interpreter.Lang.Demo.gcd_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.swap_run, Aptop.ProgramTheory.Interpreter.Lang.readToks, Aptop.ProgramTheory.Interpreter.Lang.unrefined, Aptop.ProgramTheory.Interpreter.Lang.SpecTest.holds, Aptop.ProgramTheory.Interpreter.Lang.SpecTest.wrap, Aptop.ProgramTheory.Interpreter.Lang.SpecTest.wrap_run, Aptop.ProgramTheory.Interpreter.Lang.Program.checked, Aptop.ProgramTheory.Interpreter.Lang.Demo.specs_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.unrefined_calls, Aptop.ProgramTheory.Interpreter.Lang.Action, Aptop.ProgramTheory.Interpreter.Lang.parseRefinement, Aptop.ProgramTheory.Interpreter.Lang.touch_eq, Aptop.ProgramTheory.Interpreter.Timed.runTraced, Aptop.ProgramTheory.Interpreter.Timed.runTraced_eq, Aptop.ProgramTheory.Interpreter.Lang.Program.runTraced_eq")
Named specifications, recursion, and the loops the book defines by refinement.
The book develops a program by refining named specifications, and a name on the
right of a refinement is a call of the program that refines it, as in
{uses "list_summation"}[], the name being refined included. The core syntax of
{uses "interpreter"}[] gains `call k`, which runs the program refining the `k`-th named
specification. The definitions in scope are a class with an empty default, so a
program with no calls, and every theorem proved before, need not mention them.

A call is denoted by its executions, and that is the book's reading of a
recursive refinement. The calls solve their refinements with equality: the
specification a call names is its body, with each call in the body read as the
specification it names. And they are the strongest solution: any family of
specifications that satisfies the refinements is refined by the calls, exactly as
{uses "interpreter_soundness"}[] has it for the while-loop. So whatever a
development proves by refinement holds of every terminating run, and nothing is
claimed about termination. Soundness and completeness of both interpreters, the
searching interpreters, and the projection theorem of {uses "interpreter_time"}[]
extend to calls. The ones that went by induction on the program now go by
induction on the execution, since a call's body is not a part of the call.

The exit-loop of {uses "exit_loop"}[] is "an alternative notation for $`L \Leftarrow A.\ \mathbf{if}\ b\ \mathbf{then}\ ok\ \mathbf{else}\ C.\ L`",
and the parser compiles `do A. exit when b. C od` to exactly that: a fresh
specification refined by that body, the loop being a call of it. The book's
exit-loop rule is proved for such a loop: every terminating run satisfies each
$`L` the rule establishes. `exit n when b` leaves $`n` loops, and the inner loop
is then named as the book names it, so $`P \Leftarrow \mathbf{do}\ A.\ \mathbf{do}\ B.\ \mathbf{exit}\ 2\ \mathbf{when}\ c.\ D\ \mathbf{od}.\ E\ \mathbf{od}`
becomes $`P \Leftarrow A.\ Q` with $`Q \Leftarrow B.\ \mathbf{if}\ c\ \mathbf{then}\ ok\ \mathbf{else}\ D.\ Q`.
The for-loop of {uses "for_loop"}[] is the refinement
$`F \Leftarrow \mathbf{if}\ i < n\ \mathbf{then}\ P.\ i := i+1.\ F\ \mathbf{else}\ ok`,
with the index local, the bound evaluated once, and a body that assigns the
index rejected, as the book requires.

The demonstrations are reductions in the kernel from parsed source:
- the list summation of Section 4.1.1, run from its two refinements;
- the exit-loop that counts up to $`n`, from below and from above;
- a deep exit;
- a for-loop summing $`1` to $`10`.

A specification may have parameters, `P(x, y) ⇐ ...`, called as `P(e, f)`.
That is the translation {uses "function_and_procedure"}[] proves,
$`\langle x: D \cdot B\rangle\,e = (\mathbf{new}\ x: D := e \cdot B)` when $`B` does not
assign $`x`: the arguments are all computed before any parameter is bound, and a
body that assigns a parameter is rejected. A simultaneous assignment
$`x, y := e, f` likewise computes both values before assigning either. Euclid's
algorithm as a recursive procedure and the swap $`x, y := y, x` are among the
kernel-checked demonstrations.

A specification may also stand for itself, as it does on the book's pages: in
$`z' = z \times x^y \Leftarrow \ldots` the left side is the specification, and
$`z' = z \times x^y` as a statement is a call of it. The reader makes each one a
single token, its text, so two equal texts are one specification, and everything
proved of named specifications holds of these. A call of a specification that has
no refinement is reported. `interp --check` tests that each call of such a
specification in a run ends in a state that satisfies it; the test changes no variable
of the program (`SpecTest.wrap_run`). It is a test of one run and not a proof.

A specification may also be left open, as Hehner leaves `think i` and `eat i` in the
dining philosophers (Section 8.1.2): it has a name, the variables it uses and those it
may assign, and no body. A run takes the result in which nothing changes (`touch_eq`).
`interp --trace` lists the open actions of a run with their times, and reaches the
state that the timed interpreter reaches (`runTraced_eq`).

From the command line, the Towers of Hanoi of Section 4.3, with a `tick` per
disk move, reports $`2^n - 1` moves in time $`2^n - 1`, and with the parameters
`from`, `to`, `using` it records the moves themselves.

Honest scope. The exit-loop rule is proved for the loop whose parts contain no
calls; nested loops rest on the general theorem about calls. The for-loop is
justified by the general theorem too, not by the book's for-loop rule, whose
index is a parameter where here it is a local variable. Parameters are value
parameters only; the book's variable parameters, whose aliasing it warns
against, are not here, nor are `go to` with labels in the middle of a program or
a call's write set.
:::

:::proof "interpreter_recursion"
A call is denoted by the execution relation, which is defined inductively with a
rule for a call, so the denotation stays structural. That the calls solve their
refinements is the agreement of execution and denotation, read through the
definition of a call. That they are the strongest solution is an induction on
executions, each rule matching the corresponding specification combinator and
the call rule being the hypothesis. The exit-loop rule instantiates this with the
family that is the loop's specification at the loop and everything elsewhere, the
loop's parts, having no calls, meaning the same under any reading of calls.
Completeness of the fuelled interpreters and the projection theorem are
inductions on executions, the intermediate times of a finite execution being
finite because time does not decrease.
:::

:::theorem "interpreter_channels" (parent := "programming_language_core") (tags := "programs, interpreter, channels, input, output, hehner-9.1.1") (effort := "medium") (lean := "Aptop.ProgramTheory.Interpreter.Lang.output, Aptop.ProgramTheory.Interpreter.Lang.input, Aptop.ProgramTheory.Interpreter.Lang.message, Aptop.ProgramTheory.Interpreter.Lang.check, Aptop.ProgramTheory.Interpreter.Lang.denote_output, Aptop.ProgramTheory.Interpreter.Lang.scanChans, Aptop.ProgramTheory.Interpreter.Lang.internChans, Aptop.ProgramTheory.Interpreter.Lang.Demo.even_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.even_run_empty, Aptop.ProgramTheory.Interpreter.Lang.Demo.even_runT_empty, Aptop.ProgramTheory.Interpreter.Lang.Demo.channel_run")
Input and output. {uses "communication"}[] describes a channel $`c` by a message
script, a time script and two cursors, with
$`c!\,e = M_w = e \land T_w = t \land (w := w+1)`, $`c? = (r := r+1)`,
$`c = M_{r-1}` and $`\surd c = T_r \le t`. A sequential program sees of the
message script only the messages written so far or supplied to it. So a channel
here is a list variable holding that prefix of the script, with the write cursor
its length, and a hidden read cursor. Output appends; output is proved to be the
book's $`M_w = e \land (w := w+1)` on that prefix, the messages before the cursor
unchanged. Input advances the read cursor, and when no message is there it waits:
it is an assertion that a message is there, so with the clock of
{uses "interpreter_time"}[] it waits until $`\infty`, as the book's input must
wait for a message that never comes, and without a clock it has no poststate.
The last message input is $`M_{r-1}`, and $`\surd c` says one is waiting.

In the language a name written $`c!\,e` or $`c?` is a channel. An input script
is the channel's initial value, given on the command line, and the script a
program writes prints as the list of its messages. The demonstrations run the
first example of {uses "input_output_examples"}[], $`c?.\ d!\ \mathrm{even}\ c`:
from the script $`[4]` it writes $`[\top]`, and with nothing to input it has no
poststate untimed and ends at $`t = \infty` timed. A loop that inputs while
$`\surd c` and outputs the total is also run.

Honest scope. The time script is not kept, so input does not wait for a message
to arrive at a later time. There is no concurrency here, so a message a program
reads was supplied to it rather than written by another process. A recursive
process such as $`S \Leftarrow c?.\ d!\ 2 \times c.\ S` has no terminating run,
and so shows no output.
:::

:::proof "interpreter_channels"
Output is an assignment of the script variable, so its poststate is computed
directly and the three facts about the script are list lemmas. The input
demonstrations are decided in the kernel, the timed one through the timed
interpreter.
:::

:::theorem "interpreter_concurrency" (parent := "programming_language_core") (tags := "programs, interpreter, concurrency, hehner-8.0") (effort := "medium") (lean := "Aptop.ProgramTheory.Spec.merge, Aptop.ProgramTheory.Spec.parOwn, Aptop.ProgramTheory.Interpreter.run_par, Aptop.ProgramTheory.Interpreter.denote_par, Aptop.ProgramTheory.Interpreter.runAll_par, Aptop.ProgramTheory.Interpreter.writes_par, Aptop.ProgramTheory.Interpreter.denote_par_iff, Aptop.ProgramTheory.Interpreter.Timed.mergeT, Aptop.ProgramTheory.Interpreter.Timed.denoteT_par, Aptop.ProgramTheory.Interpreter.Timed.runT_par, Aptop.ProgramTheory.Interpreter.Timed.runAllT_par, Aptop.ProgramTheory.Interpreter.Lang.parsePar, Aptop.ProgramTheory.Interpreter.Lang.assigned, Aptop.ProgramTheory.Interpreter.Lang.procWrites, Aptop.ProgramTheory.Interpreter.Lang.resolvePar, Aptop.ProgramTheory.Interpreter.Lang.resolveProgram, Aptop.ProgramTheory.Interpreter.Lang.Demo.parSwap_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.seqPar_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.parTime_runT, Aptop.ProgramTheory.Interpreter.Lang.sharePar, Aptop.ProgramTheory.Interpreter.Lang.takeItems, Aptop.ProgramTheory.Interpreter.Lang.getElem?_takeItems, Aptop.ProgramTheory.Interpreter.Lang.parseSharing, Aptop.ProgramTheory.Interpreter.Lang.Demo.items_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.three_run, Aptop.ProgramTheory.Interpreter.Lang.Demo.nested_run")
Concurrent composition. {uses "concurrent_composition"}[] requires that "$`P`
and $`Q` have completely different state variables", lets each process mention
the other's "only as constants", their initial values, and concludes that
"if we ignore time and space, concurrent composition is conjunction:
$`P \| Q = P \land Q`". With time, the composition finishes when both
processes have: $`t' = t_P \uparrow t_Q`.

The core syntax gains $`p \| q` with the variables partitioned between the two
processes. Both run from the prestate, so each sees the other's variables only
at their initial values, and the poststate has each process's own variables
from that process's run. That is proved to be the book's conjunction: a
poststate of $`p \| q` is one in which $`p`'s variables are as a run of $`p` leaves
them and $`q`'s as a run of $`q` leaves them. On the clock the composition ends at
the later of the two times. Soundness and completeness of every interpreter, the
recursion theorems and the projection theorem extend to it. A process writes
only its own variables of those it writes, so the frame check covers it.

In the language $`P \| Q` binds tighter than sequential composition and looser
than a choice. Each process owns the variables it may assign, the calls it makes
being followed through the definitions to their least solution, and two
processes that may assign the same variable are rejected. The items of an array
count as separate variables, as the dining philosophers need: when both
processes assign items of one list, each runs on its own copy and lists the
items it assigns, and the result takes from each copy the items listed. An item
that both assigned leaves no poststate, and the command line names it. This is
built from the constructs above, so the theorems about them apply. The demonstrations
run the book's examples:
- $`x := y \| y := x` exchanges the values;
- in $`(x := x+1.\ x := x-1) \| y := x`, $`y` sees only the initial $`x`;
- a process that ticks twice beside one that ticks once ends at $`t = 2`.

Honest scope. The processes cannot communicate: both start from the prestate
and neither reads what the other writes, so the communicating processes of
Chapter 9, where one inputs what the other outputs, are not executed. Which
process owns a variable is decided by what it may assign, which is the book's
partition when every variable is assigned by at most one process.
:::

:::proof "interpreter_concurrency"
The conjunction theorem compares the merged poststate with each run on its own
variables, pointwise. The interpreters run both processes and merge, and each
proof's new case pairs the two runs, with the larger of the two fuels where one
is needed. The timed finite-time projection needs the finishing time of the
composition finite exactly when both processes' are, which holds of a maximum.
:::

:::theorem "interpreter_probability" (parent := "programming_language_core") (tags := "programs, interpreter, probability, hehner-5.7") (effort := "large") (lean := "Aptop.ProgramTheory.Interpreter.run_prob, Aptop.ProgramTheory.Interpreter.denote_prob, Aptop.ProgramTheory.Interpreter.runAll_prob, Aptop.ProgramTheory.Interpreter.writes_prob, Aptop.ProgramTheory.Interpreter.Timed.runT_prob, Aptop.ProgramTheory.Interpreter.Timed.runAllT_prob, Aptop.ProgramTheory.Interpreter.leftProb, Aptop.ProgramTheory.Interpreter.rightProb, Aptop.ProgramTheory.Interpreter.scaleDist, Aptop.ProgramTheory.Interpreter.bindDist, Aptop.ProgramTheory.Interpreter.runDist, Aptop.ProgramTheory.Interpreter.mass, Aptop.ProgramTheory.Interpreter.eval_of_mem_runDist, Aptop.ProgramTheory.Interpreter.denote_of_mem_runDist, Aptop.ProgramTheory.Interpreter.SubDist, Aptop.ProgramTheory.Interpreter.subDist_runDist, Aptop.ProgramTheory.Interpreter.runDist_nonneg, Aptop.ProgramTheory.Interpreter.runDist_mass_le, Aptop.ProgramTheory.Interpreter.Lang.ratio, Aptop.ProgramTheory.Interpreter.Lang.probIf, Aptop.ProgramTheory.Interpreter.Lang.randBody, Aptop.ProgramTheory.Interpreter.Lang.Program.runDist, Aptop.ProgramTheory.Interpreter.Lang.Demo.probEx1_dist, Aptop.ProgramTheory.Interpreter.Lang.Demo.probEx2_dist, Aptop.ProgramTheory.Interpreter.Lang.Demo.probEx2_average, Aptop.ProgramTheory.Interpreter.Lang.Demo.rand_one")
Probabilistic programs. {uses "probabilistic_programming"}[] generalizes the
notations "to allow probabilistic operands":
$`\mathbf{if}\ b\ \mathbf{then}\ P\ \mathbf{else}\ Q = b \times P + (1-b) \times Q`
with $`b` a probability, and sequential composition sums over the intermediate
states. A program then denotes a distribution of final states, and "after
execution of $`P`, the average value of $`e` is $`(P.\ e)`".

The core syntax gains the probabilistic $`\mathbf{if}`. The interpreters of
{uses "interpreter_soundness"}[] read it as the choice between the branches that
have a chance, which is its support, so all their theorems extend to it. A new
interpreter reads it as the book does: from a prestate it computes the list of
final states, each with the probability of reaching it, exactly, in rationals.
Every state it gives is an execution of the program, so the support lies inside
the denotation. Every weight is a probability, and the weights sum to at most
$`1`. What is missing is the probability of not finishing within the fuel, of not
finishing at all, or of a failed $`\mathbf{ensure}`.

In the language, $`\mathbf{if}\ a/b\ \mathbf{then}\ P\ \mathbf{else}\ Q\ \mathbf{fi}`
is the book's notation. A `/` at the top of a condition can only be a
probability, since integer division is written `div`. $`x := \mathrm{rand}\ n`
gives $`x` each value below $`n` with probability $`1/n`. It is built from
probabilistic choices: take the counter with probability $`1/(n-i)` or count on.
The command line prints the distribution with `--dist`.

The demonstrations are the book's examples, decided in the kernel from their
token lists, and they agree with the values {uses "probabilistic_programming"}[]
proves:
- $`\mathbf{if}\ 1/3\ \mathbf{then}\ x := 0\ \mathbf{else}\ x := 1` gives $`1/3` and $`2/3`;
- the "slightly more elaborate example" gives
  $`(x'=2)/6 + (x'=3)/6 + (x'=5)/6 + (x'=6)/2`, with average $`4 + 2/3`;
- $`x := \mathrm{rand}\ 2.\ x := x + \mathrm{rand}\ 3`, with the book's fresh
  variable, ends at $`x = 1` with probability $`1/3`.

Honest scope. The agreement with the book's distributions is computed for these
examples, not proved for every program: no theorem says the interpreter's
weights are the book's sums in general. `rand` may be used only as the whole of
an assignment, with the book's own advice of a fresh variable for any other use.
A probability outside $`[0, 1]` is clamped, a nondeterministic choice is resolved
by its first branch, and time is not kept.
:::

:::proof "interpreter_probability"
That every state is an execution is an induction on the fuel, each probabilistic
branch being taken exactly when its probability is positive, which is the
condition of the corresponding execution rule. That the weights form a
sub-distribution is the same induction. Sequencing multiplies each weight by the
inner masses, which are at most $`1`, so the total does not grow. The
probabilistic $`\mathbf{if}`'s two branches have masses at most $`r` and $`1-r`. The
demonstrations are decided by kernel reduction of the parser and the
interpreter on rationals.
:::

:::theorem "interpreter_fast" (parent := "programming_language_core") (tags := "programs, interpreter, implementation") (effort := "small") (lean := "Aptop.ProgramTheory.Interpreter.toFun, Aptop.ProgramTheory.Interpreter.store, Aptop.ProgramTheory.Interpreter.toFun_store, Aptop.ProgramTheory.Interpreter.mergeArr, Aptop.ProgramTheory.Interpreter.toFun_mergeArr, Aptop.ProgramTheory.Interpreter.runFast, Aptop.ProgramTheory.Interpreter.runFast_eq, Aptop.ProgramTheory.Interpreter.Timed.runTFast, Aptop.ProgramTheory.Interpreter.Timed.toTState, Aptop.ProgramTheory.Interpreter.Timed.runTFast_eq, Aptop.ProgramTheory.Interpreter.Lang.Program.runFast, Aptop.ProgramTheory.Interpreter.Lang.Program.runFast_eq, Aptop.ProgramTheory.Interpreter.Lang.Program.runTFast, Aptop.ProgramTheory.Interpreter.Lang.Program.runTFast_eq")
A faster interpreter that computes the same thing. The interpreters keep the
state as a function, and each assignment wraps it in one more update, so reading
a variable after $`k` assignments takes $`k` steps and a loop runs in time
quadratic in its iterations. That is an implementation detail, so the
deterministic interpreter and its timed version are given again on a state kept
in an array, where a variable is read in constant time. Each is proved to reach
a state exactly when the interpreter of {uses "interpreter_soundness"}[], or its
timed version in {uses "interpreter_time"}[], does, and the same state.

The command line runs these, so what it prints for a deterministic run is still,
by those theorems, what the proved interpreter computes. A summation loop of a
million iterations takes a fraction of a second, where eight thousand took two.

Honest scope. The searching interpreters and the distribution interpreter still
use the function-based state. The conversion of the command line's initial
values into an array is not itself proved, though the state it builds has the
default value past the variables the program names, as the array does.
:::

:::proof "interpreter_fast"
Storing into the array, growing it with default values when the variable is past
its end, is assignment, by extensionality item by item. Merging two arrays is
merging two states, likewise. Each interpreter is then the other with the state
converted, by induction on the fuel, each case unfolding one step of both and
using those two facts.
:::

:::theorem "interpreter_network" (parent := "programming_language_core") (tags := "programs, interpreter, channels, concurrency, deadlock, hehner-9.1") (effort := "large") (lean := "Aptop.ProgramTheory.Interpreter.Network.NProc, Aptop.ProgramTheory.Interpreter.Network.PStep, Aptop.ProgramTheory.Interpreter.Network.NetSpec, Aptop.ProgramTheory.Interpreter.Network.Net.WF, Aptop.ProgramTheory.Interpreter.Network.Act, Aptop.ProgramTheory.Interpreter.Network.MStep, Aptop.ProgramTheory.Interpreter.Network.act_comm, Aptop.ProgramTheory.Interpreter.Network.ready, Aptop.ProgramTheory.Interpreter.Network.MCfg.Quiet, Aptop.ProgramTheory.Interpreter.Network.MStep.quiet, Aptop.ProgramTheory.Interpreter.Network.Waits, Aptop.ProgramTheory.Interpreter.Network.writer_waits, Aptop.ProgramTheory.Interpreter.Network.mstep_diamond, Aptop.ProgramTheory.Interpreter.Network.mstep_confluent, Aptop.ProgramTheory.Interpreter.Network.normal_unique, Aptop.ProgramTheory.Interpreter.Network.Inv, Aptop.ProgramTheory.Interpreter.Network.netSpec_of_reach, Aptop.ProgramTheory.Interpreter.Network.Path.stamp, Aptop.ProgramTheory.Interpreter.Network.blocked_descent, Aptop.ProgramTheory.Interpreter.Network.progress, Aptop.ProgramTheory.Interpreter.Network.reach_of_netSpec, Aptop.ProgramTheory.Interpreter.Network.netSpec_unique, Aptop.ProgramTheory.Interpreter.Network.deadlock_top, Aptop.ProgramTheory.Interpreter.Network.runNet, Aptop.ProgramTheory.Interpreter.Network.runNet_correct, Aptop.ProgramTheory.Interpreter.Lang.toNP, Aptop.ProgramTheory.Interpreter.Lang.toNet, Aptop.ProgramTheory.Interpreter.Lang.Demo.sendRecv_net, Aptop.ProgramTheory.Interpreter.Lang.Demo.buffer_net, Aptop.ProgramTheory.Interpreter.Lang.Demo.deadlock_net, Aptop.ProgramTheory.Interpreter.Lang.Demo.doubler_net, Aptop.ProgramTheory.Interpreter.Lang.Demo.pipeline_net, Aptop.ProgramTheory.Interpreter.Lang.Demo.poll_net, Aptop.ProgramTheory.Interpreter.Network.Book.sendRecv, Aptop.ProgramTheory.Interpreter.Network.Book.sendRecv_exists, Aptop.ProgramTheory.Interpreter.Network.Book.sendRecv_book, Aptop.ProgramTheory.Interpreter.Network.Book.buffer, Aptop.ProgramTheory.Interpreter.Network.Book.buffer_reach, Aptop.ProgramTheory.Interpreter.Network.Book.buffer_book, Aptop.ProgramTheory.Interpreter.Network.Book.mutualWait, Aptop.ProgramTheory.Interpreter.Network.Book.mutualWait_normal, Aptop.ProgramTheory.Interpreter.Network.Book.mutualWait_book")
Communicating processes, run by a machine proved equal to the book's semantics.
A network is processes, each with its own variables, its own clock and its own
read and write cursors, joined by channels, each with one writer and any number
of readers. In the book's semantics the scripts of the channels are constants
that some choice makes consistent: every process runs to completion against
them, an output finding its message, stamped with the writer's time, at its
write cursor ($`M w = e ∧ T w = t`) and an input taking the message at its read
cursor at time $`t ↑ (T r + 1)`, as in {uses "communication_timing"}[]; a channel
declaration quantifies the scripts existentially, as in
{uses "channel_declaration"}[]. A message never written makes its input wait
until $`∞`.

The machine runs the processes in turns, an output appending its message to the
channel's script, an input waiting while its message is not there. The check
$`\surd c` is the book's timed one, $`T\,r + 1 ≤ t`: it is answered once it is
settled — the next message is there, or no process can send one before now
(each has finished, or is at time $`t`, or waits for input that would bring it
there). It is *determinate* (Kahn): two steps of different processes commute — an
output only appends, two outputs are on different channels, and a settled check
stays settled, since no process can send before $`t` ever again once none can —
so the machine is confluent and reaches at most one configuration in which nothing can move,
whatever the order of turns. It is *sound*: when every process finishes, the
final states and the scripts it wrote are a behaviour of the book's semantics.
It is *complete*: a behaviour of the book's semantics in which every process
finishes at a finite time is reached by the machine. So the book's semantics has
exactly one behaviour with finite times when the machine finishes, and when the
machine stops with a process unfinished, every behaviour of the book's semantics
has a process at time $`∞`: the deadlock of {uses "deadlock"}[], derived for
every network. An executable round-robin runner computes the behaviour, and the
concrete syntax runs a program with channels and a $`\|` as a network, with
kernel-checked demonstrations: a message received one unit after it is sent, the
book's buffer, a three-stage pipeline, the deadlock, and the recursive doubler
$`S ⇐ c?. d!\,2×c. S` on input from the command line. This extends
{uses "interpreter_time"}[].

Two processes may assign items of one array. Each has its own copy and a hidden
list of the items it assigned; after the run, the array has from each copy the
items listed, and an item that two processes assigned is an error, as in
{uses "interpreter_concurrency"}[]. On b4 a hidden array of marks takes the place
of the list. The theorems are about the processes' own stores; putting the final
array together from them is checked by the self-test and not proved.

The hand expansions of Chapter 9 come out of it: as networks,
$`c!\,e \| (c?. x:= c)`, the buffer, and the mutual wait have exactly the
behaviours their channel declarations were computed to have — $`x′=e ∧ t′=t+1`,
$`x′=7 ∧ t′=t+1`, and $`t′=∞` — each shown by running the machine and the
theorems above.

Honest scope. Each process is deterministic: its chunks are in the deterministic
fragment. In the concrete syntax, a choice or a $`\|` may not surround
communication (a local variable may: it is a scope of the process). Uniqueness and
completeness are for behaviours with finite times; with a deadlock the book
leaves the messages sent at time $`∞` arbitrary, and so does this account.
:::

:::proof "interpreter_network"
Determinacy: a step of a process is determined (its chunks are deterministic,
so their timed executions are unique); steps of two processes commute, by
commuting list updates and function updates; Church–Rosser then gives
confluence, and a configuration without steps is reached only by the empty run.
Soundness: an invariant of every reachable configuration says each process got
where it is by the book's steps against any scripts extending those written so
far by messages sent no earlier than any time before which no process can send
(so a check settled by quiet gets the book's answer), and each writer's cursor
counts what it has written. Quiet lasts: a process that steps while none can
send before $`t` is at $`t` or later after its step, and sends at $`t` or
later. Completeness: follow the book's histories, which are determined by the
scripts. While some process has not finished, one can take its next step on the
machine; otherwise each unfinished process waits — for a message not yet
written, until one unit after it was sent, or at a check not settled, until its
own time. The writer of an awaited message waits until no later than it was
sent, and a check not settled waits for a message sent before now or for a
process behind it, which can only be waiting at a check itself; and the times
are finite. That is an infinite descent in a well-founded order. Each step shortens the histories left, so the machine finishes, having
written exactly the book's scripts.
:::

:::theorem "interpreter_b4" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4") (effort := "large") (lean := "Aptop.ProgramTheory.CompileB4.enc, Aptop.ProgramTheory.CompileB4.toInt32_fromInt32, Aptop.ProgramTheory.CompileB4.ecode, Aptop.ProgramTheory.CompileB4.Fits, Aptop.ProgramTheory.CompileB4.exp_runs, Aptop.ProgramTheory.CompileB4.Stmt, Aptop.ProgramTheory.CompileB4.Stmt.toProg, Aptop.ProgramTheory.CompileB4.scode, Aptop.ProgramTheory.CompileB4.SEval, Aptop.ProgramTheory.CompileB4.eval_of_sEval, Aptop.ProgramTheory.CompileB4.stmt_runs, Aptop.ProgramTheory.CompileB4.compile, Aptop.ProgramTheory.CompileB4.compile_correct, Aptop.ProgramTheory.CompileB4.load, Aptop.ProgramTheory.CompileB4.load_ready, Aptop.ProgramTheory.CompileB4.load_correct, Aptop.ProgramTheory.CompileB4.Layout.Image, Aptop.ProgramTheory.CompileB4.Layout.Laid, Aptop.ProgramTheory.CompileB4.Layout.image_of_laid, Aptop.ProgramTheory.CompileB4.Layout.Fit, Aptop.ProgramTheory.CompileB4.Layout.build, Aptop.ProgramTheory.CompileB4.Layout.build_laid, Aptop.ProgramTheory.CompileB4.enter_runs, Aptop.ProgramTheory.CompileB4.restore_runs, Aptop.ProgramTheory.CompileB4.enc_div, Aptop.ProgramTheory.CompileB4.enc_mod, Aptop.ProgramTheory.CompileB4.ArrOk, Aptop.ProgramTheory.CompileB4.VarsOk, Aptop.ProgramTheory.CompileB4.addrCode, Aptop.ProgramTheory.CompileB4.run_addr, Aptop.ProgramTheory.CompileB4.store_runs, Aptop.ProgramTheory.CompileB4.varsOk_store, Aptop.ProgramTheory.CompileB4.writeArrs, Aptop.ProgramTheory.CompileB4.sbyte_small, Aptop.ProgramTheory.CompileB4.push_runs, Aptop.ProgramTheory.CompileB4.store_loop, Aptop.ProgramTheory.CompileB4.fill_runs, Aptop.ProgramTheory.CompileB4.step_unop, Aptop.ProgramTheory.CompileB4.enc_rlt, Aptop.ProgramTheory.Interpreter.Lang.Real32.add, Aptop.ProgramTheory.Interpreter.Lang.Real32.lt, B4.step_cl, B4.step_rt, B4.step_dc, B4.step_cd, B4.runN, B4.WF, B4.dstack, B4.view, B4.getVal_setVal_self, B4.getVal_setVal_of_disjoint, B4.dpush_view, B4.dpop_view, B4.step_binop, B4.step_li, B4.step_ri, B4.step_wi, B4.step_jm, B4.step_h0, B4.step_hl")
A compiler from the integer fragment of the language to the b4 virtual machine,
proved correct. b4 is a small stack machine with byte-addressed memory, its
registers mapped into the first bytes, and data and control stacks; it has
implementations in many languages, among them one in Lean, and that one is
given a theory here: memory cells read back what was written, the stacks are
lists, a fuelled run, and what each instruction the compiler uses does to the
pointer, the stacks and memory.

Variables live in 32-bit cells above the code; an integer is kept as its two's
complement word and a binary as $`-1` or $`0`. An expression is computed on the
data stack, a conditional expression with relative hops (so the code of an
expression is the same wherever it is placed), $`∧` and $`∨` with b4's bitwise
`an` and `or` on $`-1` and $`0`; an assignment stores the top of the stack in the variable's cell;
$`\mathbf{if}` and $`\mathbf{while}` complement the condition, test it with a
conditional hop, and jump with absolute jumps. Named statements — the
specifications a program refines, and the ones the parser makes of
$`\mathbf{do}`/$`\mathbf{exit}` and $`\mathbf{for}` loops — are laid out end
to end from the start of code, each followed by a return, and a call is b4's
`cl`, which keeps the return address on the control stack. A local variable
(as parameters and simultaneous assignments use) keeps the variable's old value
on the control stack while its scope runs, and puts it back at the end. An
array — a variable holding a list, indexed $`A i` and assigned item by item,
$`A i:= e` — has a cell for each item, after the variables' cells, as many as
the list it starts with; the address of item $`i` is computed on the stack
(`li 4 ml li a ad`) and read with `ri` or written with `wi`. An array keeps its
length, so $`\#A` is a literal, and a list literal assigned whole,
$`A:= [e_0; …; e_{k-1}]`, pushes every item before storing any, from the last,
so that each item is computed from the old list.

A real is kept in a cell as its IEEE 754 single-precision bits, and the language's
operations on reals are defined as `Float32`'s on the numbers those bits stand
for, which is what b4's float instructions `fa fs fm fd fl` compute. So the
compiler is proved correct for reals relative to single-precision floats, not to
the exact rationals of a run without b4: for `--b4` the parser reads `1.5` and $`/` as
single-precision numbers, and so do the interpreters its result is checked against. An integer meeting a real is converted with `fi`, and a
real is negated by flipping its sign bit (`li $80000000 xr`). Before compiling,
`interp --b4` works out which variables and arrays hold reals, from their initial
values and what is assigned to them, and makes each operator on reals explicit.
A variable that would hold both kinds is refused. The theorem: whenever the
language's execution takes a state $`σ` to $`σ'` with every value evaluated
fitting in 32 bits, the loaded machine, run long enough, halts with the cells
holding $`σ'`. Execution in 32 bits is an execution of the language, by the
semantics of {uses "interpreter_soundness"}[].

Honest scope. The fragment is assignment, sequence, $`\mathbf{if}`,
$`\mathbf{while}`, calls of named statements (so recursion, procedures with
parameters, and the loops the parser compiles to calls) and local variables,
over integer, binary and real expressions with $`+ - ×`, $`\mathbf{div}` and
$`\mathbf{mod}` by a positive divisor, $`<`, $`=`, negation, $`¬ ∧ ∨`, conditional
expressions, items of arrays at an index inside them, and their lengths; time and
channels are compiled for networks ({uses "interpreter_swarm"}[]). Lists are
compiled only as arrays of fixed length. The converse direction, that a machine
that halts does nothing the language does not allow, is
{uses "interpreter_b4_converse"}[].
:::

:::proof "interpreter_b4"
Each instruction's effect is proved from b4's definitions: a word written into
memory reads back, as four bytes reassembled (by bit-blasting), and writing a
cell leaves disjoint cells alone; the stack heights live in register cells, so
pushing and popping is shown to append to and remove from a list. An
expression's code is proved by induction on the expression to push its value,
changing nothing else. A statement's code is proved by induction on the
32-bit execution to take the cells from $`σ` to $`σ'` and end at the end of its
code with the control stack as it found it, keeping everything below the
variables — so the code itself — intact, which is what lets a loop run its own
code again and a call find its named statement where it was laid. The
execution carries the height of the control stack, which a call or a scope
raises by one, so that the stack never overflows. The loader is shown to set up
exactly the state the theorem asks for, and the layout to put each named
statement where its calls go.
:::

:::theorem "interpreter_swarm" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, channels, concurrency") (effort := "large") (lean := "Aptop.ProgramTheory.CompileNet.SNet, Aptop.ProgramTheory.CompileNet.SAct, Aptop.ProgramTheory.CompileNet.SStep, Aptop.ProgramTheory.CompileNet.SAct.act, Aptop.ProgramTheory.CompileNet.SStep.msteps, Aptop.ProgramTheory.CompileNet.reach_of_sSteps, Aptop.ProgramTheory.CompileNet.Cont, Aptop.ProgramTheory.CompileNet.Cont.frames, Aptop.ProgramTheory.CompileNet.PRel, Aptop.ProgramTheory.CompileNet.Rel, Aptop.ProgramTheory.CompileNet.swarm_lift, Aptop.ProgramTheory.CompileNet.follow, Aptop.ProgramTheory.CompileNet.tick_runs, Aptop.ProgramTheory.CompileNet.swarm_send, Aptop.ProgramTheory.CompileNet.swarm_recv, Aptop.ProgramTheory.CompileNet.machine_sim, Aptop.ProgramTheory.CompileNet.send_sim, Aptop.ProgramTheory.CompileNet.recv_sim, Aptop.ProgramTheory.CompileNet.sim_step, Aptop.ProgramTheory.CompileNet.swarm_simulates, Aptop.ProgramTheory.CompileNet.rel_init, Aptop.ProgramTheory.CompileNet.halt_one, Aptop.ProgramTheory.CompileNet.swarm_correct, Aptop.ProgramTheory.CompileNet.swarm_book, B4.Swarm, B4.Swarm.stepAt, B4.Swarm.run, B4.getClk, B4.step_rdT, B4.step_wrT, Aptop.ProgramTheory.Interpreter.Lang.PB, Aptop.ProgramTheory.Interpreter.Lang.parseToksShadow, Aptop.ProgramTheory.Interpreter.Lang.parseB4, Aptop.ProgramTheory.Interpreter.Lang.B4Program.run, Aptop.ProgramTheory.Interpreter.Lang.B4Outcome.agrees, Aptop.ProgramTheory.Interpreter.Network.NProc, Aptop.ProgramTheory.Interpreter.Network.LStep, Aptop.ProgramTheory.Interpreter.Lang.PB.Sound, Aptop.ProgramTheory.Interpreter.Lang.PB.one_sound, Aptop.ProgramTheory.Interpreter.Lang.resolvePar_toProg, Aptop.ProgramTheory.Interpreter.Lang.shadow_sound, Aptop.ProgramTheory.Interpreter.Lang.Exp.toB4_eval, Aptop.ProgramTheory.Interpreter.Lang.Stmt.toB4_toProg, Aptop.ProgramTheory.Interpreter.Lang.divB4_eval, Aptop.ProgramTheory.Interpreter.Lang.powB4_eval")
Communicating processes, compiled to b4, run as a swarm of machines, proved to
compute the network. Each process of a network becomes its own b4 machine; the
machines run side by side and reach their channels through b4's `io`
instruction: with a value, a channel and `'s'` on the stack, the message goes on
the channel's script stamped with the machine's clock (register `T`); with a
channel and `'r'`, the next message is taken, waiting while there is none, and
the clock moves to one past its sending time if that is later. `t:= t+1` adds
one to the clock.

The theorem: every run of the network machine of {uses "interpreter_network"}[]
in which no value or time leaves 32 bits is matched step for step by a run of
the swarm, and when every process has finished, every machine halts with its
process's final variables in its cells and final time on its clock, and the
channels hold the scripts the network wrote — which is the book's semantics of
the network. The compiled statements are those of {uses "interpreter_b4"}[],
with time and communication added: a process may call named statements and
keep local variables around its communication (the network machine has a
scope of its own for that, `NProc.scope`), so a $`\mathbf{for}` loop of
outputs is a process.

The command line runs programs this way with `interp --b4`: the language's own
parser builds the compiler's statements beside each program it reads, and
reports the first construct the compiler does not take; the program is
compiled and run on one machine or a swarm. The self-test checks on the
demonstrations (among them recursion, $`\mathbf{for}`, $`\mathbf{do}` with
$`\mathbf{exit}`, and simultaneous assignment) that the machines compute what
the interpreter and the network machine do, and a run warns when a value left
32 bits, outside what the theorems cover.

Honest scope. Forward simulation, and the correspondence of deadlocks
({uses "interpreter_swarm_deadlock"}[]); that the swarm does nothing else
in general is not proved. $`\surd c` runs on the swarm too, proved in
{uses "interpreter_swarm_check"}[]. That the statements the parser builds beside a program are that
program is proved: every pair the parser builds carries the proof
(`PB.sound`), and `shadow_sound` lifts it to the parser's two results. That the
compiler's rewrites (`≠ ≤ > ≥ ⇒`, $`a ^ n`, $`\mathbf{div}` and $`\mathbf{mod}` by
a negative divisor) keep the meaning is proved too (`Exp.toB4_eval`,
`Stmt.toB4_toProg`). The further rewrites `interp --b4` makes just before
compiling are checked by the self-test, not proved: two-dimensional arrays by
rows, the operators on reals made explicit, array copies item by item, and
$`\mathit{floor}\ (\log a)` as a sum of comparisons with the powers of two. That this
sum has the value of $`\mathit{floor}\ (\log a)` for every 32-bit integer is proved
(`floorLogB4_eval`).
:::

:::proof "interpreter_swarm"
What is left of a process is related to the machine's code by a relation that
lays the statements out one after another from the pointer, allowing the jumps
that `if` and `while` leave behind. Each step of the network is then simulated:
the machine first follows any jumps, then runs the code of the statement at
hand, by the lemmas for expressions, assignments and conditions of the
compiler's proof, by a lemma for the clock, or by the swarm's `io` for
communication; runs of a single machine are runs of the swarm, since they never
touch `io`. Writes go to the cells above the code, so the code, and with it what
is left of every process, survives them. Returns and the ends of scopes are
part of what is left, matched entry by entry with the control stack. At the
end each machine follows its jumps to `hl` and halts.
:::

:::theorem "interpreter_swarm_deadlock" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, channels, concurrency, deadlock, hehner-9.1.8") (effort := "medium") (lean := "Aptop.ProgramTheory.CompileNet.Eff, Aptop.ProgramTheory.CompileNet.stepAt_eff, Aptop.ProgramTheory.CompileNet.apply_comm, Aptop.ProgramTheory.CompileNet.swarm_diamond, Aptop.ProgramTheory.CompileNet.swarm_confluent, Aptop.ProgramTheory.CompileNet.Stuck, Aptop.ProgramTheory.CompileNet.stuck_unique, Aptop.ProgramTheory.CompileNet.run_spec, Aptop.ProgramTheory.CompileNet.SNet.Waiting, Aptop.ProgramTheory.CompileNet.SNet.Waiting.normal, Aptop.ProgramTheory.CompileNet.waiting_book, Aptop.ProgramTheory.CompileNet.wait_one, Aptop.ProgramTheory.CompileNet.stuck_of_waiting, Aptop.ProgramTheory.CompileNet.never_halts, Aptop.ProgramTheory.CompileNet.no_finish_of_stuck, Aptop.ProgramTheory.CompileNet.no_finish_of_run, B4.Swarm.owner")
A swarm that stops is a network that deadlocks. Each channel of the swarm has
one writer, its owner; a send by any other machine waits forever. Then steps of
different machines commute — a send appends to its own channel, and a receive
that could take a message still finds it after another machine's send — so the
swarm is confluent, and reaches at most one state in which no machine can move,
whatever order its machines run in.

The theorems, for a network compiled as in {uses "interpreter_swarm"}[]: when
the network, in 32 bits, reaches a deadlock — every process finished or waiting
for input on its channel that has no message at its cursor, and not all
finished — the swarm reaches a state where no machine can move and some machine
is still waiting, and every run of the swarm that stops, stops there; the
network machine of {uses "interpreter_network"}[] is then deadlocked as well,
so in every behaviour of the book's semantics some process ends at time
$`∞`. Conversely, when the swarm stops with some machine not halted, the
network has no run in 32 bits in which every process finishes — which is what
`interp --b4` reports as a deadlock.

Honest scope. Within 32 bits: a network whose only runs leave 32 bits is not
covered, and the converse speaks of runs in 32 bits.
:::

:::proof "interpreter_swarm_deadlock"
A step of a machine is an effect — replace the machine, and append to a channel
or replace its cursors — and the step is the same effect in any swarm that has
the same machine and cursors and whose channels have grown. Two effects of
different machines commute: replacements of different machines and cursors do,
and two appends are on different channels, by the owners. So the swarm has the
diamond property, is confluent by Church–Rosser, and has at most one stuck state
reachable. From a deadlock of the network, the simulation brings the swarm into
agreement with it; each machine whose process finished then halts, and each one
whose process waits runs to its `io` and waits for a message that its channel's
script, which the swarm holds, does not have: no machine can move. If the
network could also finish in 32 bits, the simulation would bring the swarm to a
state with every machine halted, also stuck — the same state, by uniqueness,
which is a contradiction.
:::

:::theorem "interpreter_swarm_check" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, channels, concurrency") (effort := "medium") (lean := "Aptop.ProgramTheory.CompileNet.swarm_check, Aptop.ProgramTheory.CompileNet.io_pre, Aptop.ProgramTheory.CompileNet.answer_sim, Aptop.ProgramTheory.CompileNet.check_sim, Aptop.ProgramTheory.CompileNet.Parked, Aptop.ProgramTheory.CompileNet.MRel, Aptop.ProgramTheory.CompileNet.RelK, Aptop.ProgramTheory.CompileNet.sim_stepK, Aptop.ProgramTheory.CompileNet.SNet.Pending, Aptop.ProgramTheory.CompileNet.SCfg.Earliest, Aptop.ProgramTheory.CompileNet.QStep, Aptop.ProgramTheory.CompileNet.quiet_of_pending, Aptop.ProgramTheory.CompileNet.QStep.msteps, Aptop.ProgramTheory.CompileNet.KStep, Aptop.ProgramTheory.CompileNet.runK_spec, Aptop.ProgramTheory.CompileNet.park_all, Aptop.ProgramTheory.CompileNet.bestF_spec, Aptop.ProgramTheory.CompileNet.settle_step, Aptop.ProgramTheory.CompileNet.settle_sim, Aptop.ProgramTheory.CompileNet.swarm_simulatesK, Aptop.ProgramTheory.CompileNet.swarm_correctK, Aptop.ProgramTheory.CompileNet.swarm_bookK, B4.Swarm.settle, B4.Swarm.runK")
$`\surd c` on the swarm. A check compiles to `c 'k' io` and stores the answer.
When the message at the read cursor is there, the swarm answers whether it was
sent before the machine's clock. That is the network machine's answer, so a
check of this kind is one more step in the simulation of
{uses "interpreter_swarm"}[]. When the message is not there, the runner
(`Swarm.runK`) waits until no machine can move. It then settles the check of
the machine with the earliest clock (the first of those) to false. The network
machine of {uses "interpreter_network"}[] settles a check to false once no
process can send before now.

The theorems take the network's runs in 32 bits in the runner's order: a step
of a process, or, when every process has finished or waits for a message that
is not there, the earliest check answered false. Such a settling is a step of
the network machine: everything waits, so no process can send before the
earliest check's time. The swarm runs on to the same point, and its runner
settles the same check. So every such run is a run of the swarm with its
runner. When every process finishes, every machine halts holding its process's
final state and time, and the channels hold the scripts — a behaviour of the
book's semantics.

Honest scope. The network machine may also settle a check early, while other
processes can still move, provided none can send before now. Such runs are not
in the runner's order and are not covered. The network machine is confluent,
so every run that finishes ends in the same final state. But it is not proved
that a network with such a run also has a run in the runner's order.
:::

:::proof "interpreter_swarm_check"
With the message there, the machine runs `li c; li 'k'`, the swarm answers
from the message's time and the machine's clock, which encode the network's
times, and `li x; wi` stores the answer: `ready`. To relate a swarm whose
machines wait, a machine may also have run on to the `io` its process waits at,
or have halted when its process has finished; the simulation of a step carries
over, an input or a check resuming from the `io`. When everything waits, each
machine runs on to its `io` or halts. Then none can move: an input or a check
finds no message, and a halted machine does nothing. The machines the runner
may settle are exactly those at a check, with clocks the processes' times. Its
search keeps the first with the least clock, which is the process the network
settles, since the earliest is unique. The answer, false, is stored as before.
:::

:::theorem "interpreter_alloc" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, arrays, memory allocation") (effort := "large") (lean := "Aptop.ProgramTheory.Alloc.Blk, Aptop.ProgramTheory.Alloc.absorb, Aptop.ProgramTheory.Alloc.claim, Aptop.ProgramTheory.Alloc.alloc, Aptop.ProgramTheory.Alloc.free, Aptop.ProgramTheory.Alloc.Chain, Aptop.ProgramTheory.Alloc.allocStmt, Aptop.ProgramTheory.Alloc.allocSrc, Aptop.ProgramTheory.Alloc.freeStmt, Aptop.ProgramTheory.Alloc.merge_runs, Aptop.ProgramTheory.Alloc.take_runs, Aptop.ProgramTheory.Alloc.search_runs, Aptop.ProgramTheory.Alloc.alloc_sEval, Aptop.ProgramTheory.Alloc.free_sEval, Aptop.ProgramTheory.Alloc.alloc_eval, Aptop.ProgramTheory.Alloc.alloc_on_b4, Aptop.ProgramTheory.Alloc.alloc_on_b4', Aptop.ProgramTheory.Interpreter.Lang.allocSrc_reads, Aptop.ProgramTheory.Alloc.alloc_bytes, B4.Heap.alloc, B4.Heap.alloc_scale, B4.MM.alloc")
A memory allocator, written in the language and proved. It is the allocator of
b4's `mm.b4a` (first fit, merging free neighbours as it searches, splitting off
what a request leaves), rewritten over an array $`M` of cells: the heap is a
chain of blocks, each a three-cell header — the next block ($`-1` at the last),
the size of its data, and whether it is used — followed by its data.

The theorems: on a heap whose chain holds the blocks $`bs`, asked for $`n`
cells, the program runs in 32 bits and leaves a heap holding exactly what the
list-level model $`\mathit{alloc}\ n\ bs` says — the blocks merged as far as
the search went, the one taken split when what is left is at least seven cells
— answering in $`r` where the data of the block taken starts, or $`-1` when no
block is big enough; $`M\ (r-1):= 0` frees it again, as the model's
$`\mathit{free}`. Being execution in 32 bits, this is an execution of the
language and, by {uses "interpreter_b4"}[], what the compiled program does on
b4: loaded with a heap of up to 16000 cells, the machine halts with the
heap's cells holding the model's blocks.

The program's source text, tokenized and read by `interp --b4`'s parser, is
the statement proved: the kernel checks it (`Lang.allocSrc_reads`).

The model is the b4 repository's one model of the allocator, `B4.Heap.alloc`,
counted in cells (a header of 3, a split at 7); `B4.MM.alloc`, the model of
`mm.b4a`, is the same model counted in bytes (a header of 12, a split at 28), and
on blocks four times the size it does the same, with offsets four times
(`alloc_bytes`).

`mm.b4a` itself is proved against its model in {uses "mm_b4a"}[].
:::

:::proof "interpreter_alloc"
The heap is related to the blocks by a chain predicate that reads only the
headers it reaches, so writing any other cell keeps it (a frame lemma), and
blocks before a position are kept as a continuation: whatever chain starts
there, the whole heap holds those blocks followed by it, in any memory that
agrees below. The merging loop is proved by induction on the blocks after the
current one: a free neighbour is absorbed by two header writes, and the chain
after it is untouched. Taking a block is six writes when it splits — a new
header inside the block's data, before the next block — and one otherwise. The
search loop is proved by induction on the number of blocks, each round taking
a used block or a merged free block that is too small into the blocks before.
Every expression is shown to fit in 32 bits from the heap's bound.
:::

:::theorem "mm_b4a" (parent := "programming_language_core") (tags := "virtual machine, b4, assembly, memory allocation") (effort := "large") (lean := "Aptop.ProgramTheory.MM.CodeAt, Aptop.ProgramTheory.MM.codeAt_load, Aptop.ProgramTheory.MM.Reaches, Aptop.ProgramTheory.MM.Reaches.trace, Aptop.ProgramTheory.MM.Chain, Aptop.ProgramTheory.MM.HeapAt, Aptop.ProgramTheory.MM.FreeIn, Aptop.ProgramTheory.MM.merge_reaches, Aptop.ProgramTheory.MM.claim_reaches, Aptop.ProgramTheory.MM.search_reaches, Aptop.ProgramTheory.MM.allocWord, Aptop.ProgramTheory.MM.Calls, Aptop.ProgramTheory.MM.Returns, Aptop.ProgramTheory.MM.mm_init, Aptop.ProgramTheory.MM.mm_alloc, Aptop.ProgramTheory.MM.mm_free, Aptop.ProgramTheory.MM.mm_free_zero, Aptop.ProgramTheory.MM.alloc_size, Aptop.ProgramTheory.MM.HeapAt.blocks, Aptop.ProgramTheory.MM.enter_calls, Aptop.ProgramTheory.MM.boot_ready, B4.MM.code, B4.MM.init, B4.MM.alloc, B4.MM.free, B4.MM.round")
b4's own allocator, `mm.b4a`, proved: the bytes that its assembly source
assembles to do on the machine what the model does on a list of blocks. The heap
is in memory from an address $`b` after the code: each block a 12-byte header -
the next block ($`0` at the last), the size of its data, whether it is used -
and its data, then the next block.

The theorems: a machine that calls a routine is, after some number of steps,
back at the return address (or halted, if that is $`0`), its stacks as they
were but for the arguments and the answer. `mm-init` leaves one free block that
fills the arena, or an empty heap if there is no room for a header. `mm-alloc`
leaves the blocks that $`\mathit{alloc}` gives for the size asked for, rounded
up to whole cells and at least one, and answers the address of the data of the
block taken; it answers $`0` if no block is big enough, and also, with the
heap as it was, if the size is negative or too big to round. `mm-free` of the
data of a block leaves the blocks that $`\mathit{free}` gives, and ignores $`0`.

They also bound what is written: `mm-alloc` changes only its variables and bytes
that were in free blocks, so the data in use is safe, and `mm-free` changes only
the mark of the block freed. A block that `mm-alloc` answers may be given to
`mm-free` (`alloc_size`).

Honest scope. The arena must lie after the code and within the 64 KB of memory,
and the stacks must have a few items free. `mm-size` and `mm-count` are not
proved; b4's random test covers them. The machine is run by `runN`, a number of
steps, since nothing can be proved of the partial `run`.
:::

:::proof "mm_b4a"
The code is run symbolically. A trace is a list of the instructions met from an
address on, with the way each branch goes; that it is in the assembled bytes is
decided by the kernel, and one theorem (`Reaches.trace`) turns it into a weakest
precondition to prove about the stacks and the memory. The merging loop is
proved by induction on the blocks after the one in hand, and the search by
induction on the number of blocks. Each write is to a variable or in a free
block, so the headers of the other blocks, and the code, stay as they are.
:::

:::theorem "interpreter_backtrack" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, backtracking, hehner-5.4.0") (effort := "large") (lean := "Aptop.ProgramTheory.CompileBT.BCfg, Aptop.ProgramTheory.CompileBT.BStep, Aptop.ProgramTheory.CompileBT.BFails, Aptop.ProgramTheory.CompileBT.RecOk, Aptop.ProgramTheory.CompileBT.BRel, Aptop.ProgramTheory.CompileBT.copy_runs, Aptop.ProgramTheory.CompileBT.save_runs, Aptop.ProgramTheory.CompileBT.pop_runs, Aptop.ProgramTheory.CompileBT.rt_runs, Aptop.ProgramTheory.CompileBT.sim_act, Aptop.ProgramTheory.CompileBT.sim_choice, Aptop.ProgramTheory.CompileBT.sim_ensureT, Aptop.ProgramTheory.CompileBT.sim_ensureF, Aptop.ProgramTheory.CompileBT.sim_fail, Aptop.ProgramTheory.CompileBT.sim_done, Aptop.ProgramTheory.CompileBT.bt_step, Aptop.ProgramTheory.CompileBT.bt_steps, Aptop.ProgramTheory.CompileBT.bt_init, Aptop.ProgramTheory.CompileBT.bt_success, Aptop.ProgramTheory.CompileBT.bt_failure, Aptop.ProgramTheory.CompileBT.BFull, Aptop.ProgramTheory.CompileBT.guard_room, Aptop.ProgramTheory.CompileBT.sim_full, Aptop.ProgramTheory.CompileBT.bt_full, Aptop.ProgramTheory.CompileB4.guardCode, Aptop.ProgramTheory.CompileBT.EvalK, Aptop.ProgramTheory.CompileBT.Sol, Aptop.ProgramTheory.CompileBT.bstep_sol, Aptop.ProgramTheory.CompileBT.bt_sound, Aptop.ProgramTheory.CompileBT.bt_fail_sound, Aptop.ProgramTheory.CompileB4.Layout.rt, Aptop.ProgramTheory.CompileB4.RT.copy, Aptop.ProgramTheory.CompileB4.RT.save, Aptop.ProgramTheory.CompileB4.RT.pop, Aptop.ProgramTheory.CompileB4.failCode, Aptop.ProgramTheory.CompileB4.Keeps")
Backtracking — $`P\ \mathbf{or}\ Q` and $`\mathbf{ensure}\ c` of Section 5.4.0 —
compiled to b4 and proved. A choice keeps a *choice point* above the variables'
cells: the address of the code of the other choice, and a copy of every cell;
then it runs the first choice. A false $`\mathbf{ensure}` takes the last
choice point back — the copy into the cells — and jumps to the other choice;
with none left, it sets a flag and halts. The code that keeps choice points is
itself written in the language, over one array of memory's words, and compiled
by the verified compiler; only the indirect jump to the other choice is
written by hand.

The language's backtracking is an abstract machine: what is left to run, its
state, and the choice points, each what is left and the state to go back to.
The theorems: the loaded machine simulates it step for step, so when
backtracking runs to the end, the machine halts with the flag clear and the
cells holding the state it ends in, and when backtracking fails, the machine
halts with the flag set. What backtracking ends with is a poststate of the
program, by the semantics of {uses "interpreter_soundness"}[], and when it
fails the program has no poststate at all. `interp --b4` runs it, and its
self-test checks it against the interpreter's search.

A choice first checks that there is room for another choice point. When there
is none, it sets the flag to $`-2` and halts, and this is proved too: the
machine never writes a choice point where there is no room for it.

Honest scope. Choices and failing $`\mathbf{ensure}`s are covered outside
calls and local scopes, for a lone program (no channels, no $`\|`), without
time, and in 32 bits. A search that never ends is not covered.
:::

:::proof "interpreter_backtrack"
The runtime's three programs — copy words, keep a choice point, take one back
— are proved as programs, by induction on the words left to copy, about a list
of integers; the verified compiler runs them on the machine's words. Statement
runs are shown to leave memory above the cells alone, and below the base the
code, so choice points survive the program's own steps, which are simulated as
for a network's process. A choice is the runtime's save, then the first
choice's code; a false $`\mathbf{ensure}` jumps to the failure code, which
reads the count, takes the copy back and jumps, through the control stack, to
the other choice's code — which, kept with the choice point, runs what is left.
Every step of the abstract machine keeps the set of solutions — what is left
and every choice point — exactly, so its end is a solution of the start, and a
failure, with nothing left, shows the start has none.
:::

:::theorem "interpreter_b4_fault" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, arrays") (effort := "medium") (lean := "Aptop.ProgramTheory.CompileB4.FAULT, Aptop.ProgramTheory.CompileB4.guard_code, Aptop.ProgramTheory.CompileB4.guard_runs, Aptop.ProgramTheory.CompileB4.SFault, Aptop.ProgramTheory.CompileB4.FRuns, Aptop.ProgramTheory.CompileB4.fault_runs, Aptop.ProgramTheory.CompileB4.compile_fault, Aptop.ProgramTheory.CompileB4.load_fault, Aptop.ProgramTheory.CompileB4.inBounds, Aptop.ProgramTheory.CompileB4.bound, Aptop.ProgramTheory.Interpreter.Lang.Exp.guards, Aptop.ProgramTheory.CompileB4.Stmt.guarded, Aptop.ProgramTheory.CompileB4.Checked, Aptop.ProgramTheory.CompileB4.IsGuard, Aptop.ProgramTheory.CompileB4.guards_pass, Aptop.ProgramTheory.CompileB4.guarded_complete, Aptop.ProgramTheory.CompileB4.Gd, Aptop.ProgramTheory.CompileB4.gd_guarded, Aptop.ProgramTheory.CompileB4.gd_sound, Aptop.ProgramTheory.CompileB4.guarded_sound")
An index outside its array stops the machine. The theorems of
{uses "interpreter_b4"}[] speak of runs in which every index stays inside its
array. Outside one, the code of `A i` reads, and the code of `A i:= e` writes,
wherever the address it computes points. So `interp --b4` puts a run-time check
before every access to an array: a statement `guard (0 ≤ i ∧ i < k)`, for `A` of
`k` cells. These checks come in the order the code computes the expression, so
the check for `A (B j)` follows the one for `B j`. In a loop they come before
every test of the condition. As a program a check is `ok`. Its code tests the
condition and goes on if it holds. If it does not, the code halts the machine
with `-3` alone on the stack, and `interp --b4` reports that an index left its
array.

The theorems:
- A run in 32 bits that reaches a check that fails, every step before it in 32
  bits, halts the machine with `-3` on the stack.
- The checks never stop a run that stays inside its arrays: a run of the
  program in 32 bits is a run of its checked version.
- Conversely, a run of the checked version in 32 bits is a run of the program.

So on the checked program, every run in 32 bits that keeps its indices inside
its arrays is computed as before, and one that does not stops at the check.

Honest scope. A two-dimensional array is laid out by rows, and its index is
checked against all its cells: `A i j` with `j` past the end of a row but inside
the array reads the next row's item, as the flattened program says. Values
leaving 32 bits are not checked: the machine's arithmetic wraps, and nothing is
proved about such runs.
:::

:::proof "interpreter_b4_fault"
A check compiles to its condition, the test of an `if`, and two jumps: to
`li -3 hl` when the condition is false, past it when it is true. A run that
fails a check runs the code of what comes before it as in {uses "interpreter_b4"}[],
each statement's code ending where the next one's starts. It then runs the
code of the statement around the check up to the check, and the check itself
halts. In a run in 32 bits every index is inside its array, so each check's
condition fits and holds, and a check is `ok`. Conversely, a statement with
checks put in (before, after, or inside its parts) does what the statement
does, since a check changes nothing.
:::

:::theorem "interpreter_b4_converse" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, backtracking") (effort := "medium") (lean := "Aptop.ProgramTheory.CompileNet.Idle, Aptop.ProgramTheory.CompileNet.machine_sim, Aptop.ProgramTheory.CompileConverse.RunsFor, Aptop.ProgramTheory.CompileConverse.le_of_halts, Aptop.ProgramTheory.CompileConverse.size, Aptop.ProgramTheory.CompileConverse.bt_step_progress, Aptop.ProgramTheory.CompileConverse.Final, Aptop.ProgramTheory.CompileConverse.reaches_final, Aptop.ProgramTheory.CompileConverse.Stuck, Aptop.ProgramTheory.CompileConverse.converse")
The converse of {uses "interpreter_b4"}[] and {uses "interpreter_backtrack"}[]: the
machine does nothing the language disallows. If the loaded machine halts, one of
four things holds:
- the program ends in a state $`t` that the language's semantics allows, the
  machine's cells hold $`t`, and the failure flag is clear;
- the program has no poststate at all, and the flag is $`-1`;
- the search ran out of room for choice points, and the flag is $`-2`;
- the language's own 32-bit execution got stuck on the way: some value would
  have left 32 bits, an index its array, or the program used what the compiler
  leaves out.

The theorem is stated of backtracking's abstract machine. For a program without
$`\mathbf{or}` and $`\mathbf{ensure}` that is simply its 32-bit run.

Honest scope. A machine that does not halt is not covered, and neither are
networks on a swarm.
:::

:::proof "interpreter_b4_converse"
Every step of the 32-bit execution either moves the machine at least one
instruction, or is idle (an $`\mathbf{ok}`, the split of a sequence, an empty list
literal, a true $`\mathbf{ensure}`) and makes what is left to run smaller. A choice
or a failure changes the machine's count of choice points, so it moves it. The
machine is deterministic, so a machine that halts after $`N` instructions reached
every state on its way within $`N` instructions. The pair (instructions still to
come, size of what is left) then goes down at every step of the execution, which
therefore reaches a configuration with no step after it: the end, a failure, or
stuck. At the end, the forward theorem puts the end state in the machine's cells,
and a halted machine stays as it is. At a failure, the machine has set its flag.
:::

:::theorem "interpreter_prob_b4" (parent := "programming_language_core") (tags := "programs, compiler, virtual machine, b4, probability, hehner-5.7") (effort := "medium") (lean := "Aptop.ProgramTheory.CompileB4.randStmt, Aptop.ProgramTheory.CompileB4.randStmt_toProg, Aptop.ProgramTheory.CompileProb.next, Aptop.ProgramTheory.CompileProb.fix, Aptop.ProgramTheory.CompileProb.coin, Aptop.ProgramTheory.CompileProb.Des, Aptop.ProgramTheory.CompileProb.des_det, Aptop.ProgramTheory.CompileProb.Agree, Aptop.ProgramTheory.CompileProb.eval_agree, Aptop.ProgramTheory.CompileProb.coin_true, Aptop.ProgramTheory.CompileProb.coin_false, Aptop.ProgramTheory.CompileProb.det_sound, Aptop.ProgramTheory.CompileProb.det_eval")
Probabilistic choice — $`\mathbf{if}\ a/b\ \mathbf{then}\ P\ \mathbf{else}\ Q\ \mathbf{fi}`
and $`x:= \mathit{rand}\ n` of Section 5.7 — on b4. Before it is compiled, each
choice is made deterministic: a hidden variable holds a seed, which the choice
advances by one step of the Lehmer generator $`z ↦ 16807 z \bmod (2^{31}-1)`
(by Schrage's method, so every value stays within 32 bits), and the choice
takes $`P` when $`z \bmod b < a`. The deterministic program is compiled and
proved like any other ({uses "interpreter_b4"}[]). The theorem: whatever it
computes in 32 bits, the original program may compute, but for the seed — a
branch is taken only when it has a chance, since $`0 ≤ z \bmod b < b`. That the
coin is fair, $`z \bmod b` spread evenly, is the generator's quality and is not
proved; `interp --b4` seeds it from the clock (or `--seed`), and its self-test
checks, over many seeds, that every outcome is one the program may have.
:::

:::proof "interpreter_prob_b4"
By induction on the 32-bit execution of the deterministic program, related to the
original by a relation that also admits a choice part way through, after the
seed has moved on: the seed's own statements keep every other variable, the
original's expressions do not read the seed and so have the same values in
states that agree but for it, and a coin that comes up heads ($`z \bmod b < a`)
shows $`0 < a/b`, tails ($`a ≤ z \bmod b`) shows $`a/b < 1`.
:::
