import Aptop.Exercises.Basic
import Aptop.ProgramTheory.Programs
import Aptop.Concurrency.ListConcurrency

namespace Aptop.Exercises.Ch4

open Aptop.Exercises
open Aptop.ProgramTheory Aptop.ProgramTheory.Spec
open Aptop.DataStructures

/-! aPToP Exercise 121 is proved as a calculation in aPToP's notation (`Aptop.Exercises.Calc`):
all eleven parts, `Aptop.Exercises.Calc.Ch4.ex121a` … `ex121k`, from `calc/ch4.calc`. -/

/-- **Exercise 122**: `S` is satisfiable for prestate `s` exactly when
`S. ⊤` holds. The latter is independent of the final state `s'`. -/
theorem exercise_122 {σ : Type*} (S : Spec σ) (s s' : σ) :
    Satisfiable S s ↔ seq S top s s' := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, h, trivial⟩
  · rintro ⟨m, h, _⟩
    exact ⟨m, h⟩

/-- aPToP Exercise 123: Let x be an integer state variable. Is the following speci cation implementable? -/
theorem exercise_123 : Statement 123 := by
  -- exercise 123: statement only, proof deferred
  sorry

/-- aPToP Exercise 124: Let n be a natural state variable. Is the following speci cation implementable? -/
theorem exercise_124 : Statement 124 := by
  -- exercise 124: statement only, proof deferred
  sorry

/-- aPToP Exercise 125: Here are four speci cations in integer variables x and y . -/
theorem exercise_125 : Statement 125 := by
  -- exercise 125: statement only, proof deferred
  sorry

/-- aPToP Exercise 126: A speci cation is transitive if, for all states a , b , and c , if it allows the state to change -/
theorem exercise_126 : Statement 126 := by
  -- exercise 126: statement only, proof deferred
  sorry

/-- aPToP Exercise 127: Prove or disprove -/
theorem exercise_127 : Statement 127 := by
  -- exercise 127: statement only, proof deferred
  sorry

/-- aPToP Exercise 128: Prove -/
theorem exercise_128 : Statement 128 := by
  -- exercise 128: statement only, proof deferred
  sorry

/-- aPToP Exercise 129: Prove -/
theorem exercise_129 : Statement 129 := by
  -- exercise 129: statement only, proof deferred
  sorry

/-- aPToP Exercise 130: (rolling) -/
theorem exercise_130 : Statement 130 := by
  -- exercise 130: statement only, proof deferred
  sorry

/-- aPToP Exercise 131: For which kinds of speci cations P and Q is the following a theorem: -/
theorem exercise_131 : Statement 131 := by
  -- exercise 131: statement only, proof deferred
  sorry

/-- aPToP Exercise 132: What is wrong with the following proof: -/
theorem exercise_132 : Statement 132 := by
  -- exercise 132: statement only, proof deferred
  sorry

/-- aPToP Exercise 133: We have Re nement by Steps, Re nement by Parts, and Re nement by Cases. In this -/
theorem exercise_133 : Statement 133 := by
  -- exercise 133: statement only, proof deferred
  sorry

/-- aPToP Exercise 134: Write a formal speci cation of the following problem: change the value of list variable -/
theorem exercise_134 : Statement 134 := by
  -- exercise 134: statement only, proof deferred
  sorry

/-- aPToP Exercise 135: Let x and n be natural variables. Find a speci cation P such that both the following -/
theorem exercise_135 : Statement 135 := by
  -- exercise 135: statement only, proof deferred
  sorry

/-! aPToP Exercise 136 is proved as a calculation in aPToP's notation (`Aptop.Exercises.Calc`):
both parts, `Aptop.Exercises.Calc.Ch4b.ex136a` and `ex136b`, from `calc/ch4b.calc`. -/

/-! aPToP Exercise 137 is proved as a calculation in aPToP's notation (`Aptop.Exercises.Calc`):
all eight parts, `Aptop.Exercises.Calc.Ch4c.ex137a` … `ex137h`, from `calc/ch4c.calc`. -/

/-- aPToP Exercise 138: (factorial) In natural variables n and f prove -/
theorem exercise_138 : Statement 138 := by
  -- exercise 138: statement only, proof deferred
  sorry

/-! aPToP Exercise 139 is proved as a calculation in aPToP's notation (`Aptop.Exercises.Calc`):
`Aptop.Exercises.Calc.Ex139.P_refinement_1`, from `calc/ex139.calc`. -/

/-! aPToP Exercise 140 is proved as a calculation in aPToP's notation (`Aptop.Exercises.Calc`):
`Aptop.Exercises.Calc.R_refinement_1` and `Q_refinement_1`, from `calc/sum.spec.calc` and `calc/sum.calc`. -/

/-- aPToP Exercise 141: Let s and n be number variables. Let Q be a speci cation de ned as -/
theorem exercise_141 : Statement 141 := by
  -- exercise 141: statement only, proof deferred
  sorry

/-- aPToP Exercise 142: (square) Let s and n be natural variables. Find a speci cation P such that both the -/
theorem exercise_142 : Statement 142 := by
  -- exercise 142: statement only, proof deferred
  sorry

/-- aPToP Exercise 143: In natural variables s and n prove -/
theorem exercise_143 : Statement 143 := by
  -- exercise 143: statement only, proof deferred
  sorry

/-- aPToP Exercise 144: Let x be an integer variable. Prove the re nement -/
theorem exercise_144 : Statement 144 := by
  -- exercise 144: statement only, proof deferred
  sorry

/-- aPToP Exercise 145: Let x be an integer variable and let P = x =0 . Prove the re nement -/
theorem exercise_145 : Statement 145 := by
  -- exercise 145: statement only, proof deferred
  sorry

/-- aPToP Exercise 146: Let n be a natural variable. Here is a re nement. -/
theorem exercise_146 : Statement 146 := by
  -- exercise 146: statement only, proof deferred
  sorry

/-- aPToP Exercise 147: Let x be an integer variable, and let t be the time variable. Find the strongest -/
theorem exercise_147 : Statement 147 := by
  -- exercise 147: statement only, proof deferred
  sorry

/-- aPToP Exercise 148: Let x be an integer variable, and let t be the time variable. Prove the re nement -/
theorem exercise_148 : Statement 148 := by
  -- exercise 148: statement only, proof deferred
  sorry

/-- aPToP Exercise 149: Let x be an integer variable. Is the re nement -/
theorem exercise_149 : Statement 149 := by
  -- exercise 149: statement only, proof deferred
  sorry

/-- aPToP Exercise 150: Let x be an integer variable. Let P be a speci cation re ned as follows. -/
theorem exercise_150 : Statement 150 := by
  -- exercise 150: statement only, proof deferred
  sorry

/-- aPToP Exercise 151: Let x and y be natural variables. Here is a re nement. -/
theorem exercise_151 : Statement 151 := by
  -- exercise 151: statement only, proof deferred
  sorry

/-- aPToP Exercise 152: Let n be natural and let i and j be natural variables. Here are two re nements. -/
theorem exercise_152 : Statement 152 := by
  -- exercise 152: statement only, proof deferred
  sorry

/-- aPToP Exercise 153: Let i be an integer variable. Add time according to the recursive measure, and then nd -/
theorem exercise_153 : Statement 153 := by
  -- exercise 153: statement only, proof deferred
  sorry

/-- aPToP Exercise 154: Let the variables be x, y: int . Write a program to re ne speci cation ¬ok . Prove your -/
theorem exercise_154 : Statement 154 := by
  -- exercise 154: statement only, proof deferred
  sorry

/-- aPToP Exercise 155: Find a nite function f of natural variables i and j to serve as an upper bound on the -/
theorem exercise_155 : Statement 155 := by
  -- exercise 155: statement only, proof deferred
  sorry

/-- aPToP Exercise 156: Let P mean that the nal values of natural variables a and b are the largest exponents -/
theorem exercise_156 : Statement 156 := by
  -- exercise 156: statement only, proof deferred
  sorry

/-- aPToP Exercise 157: (Zeno) Here is a loop. -/
theorem exercise_157 : Statement 157 := by
  -- exercise 157: statement only, proof deferred
  sorry

/-- aPToP Exercise 158: Let t be the time variable. Can we prove the re nement -/
theorem exercise_158 : Statement 158 := by
  -- exercise 158: statement only, proof deferred
  sorry

/-- aPToP Exercise 159: Let n and r be natural variables in the re nement -/
theorem exercise_159 : Statement 159 := by
  -- exercise 159: statement only, proof deferred
  sorry

/-- aPToP Exercise 160: You are given a predicate prime with domain nat such that prime n is ⊤ if n is a -/
theorem exercise_160 : Statement 160 := by
  -- exercise 160: statement only, proof deferred
  sorry

/-- aPToP Exercise 161: (running total) Given list variable L and any other variables you need, write a program -/
theorem exercise_161 : Statement 161 := by
  -- exercise 161: statement only, proof deferred
  sorry

/-- aPToP Exercise 162: (cube) Write a program that cubes using only addition, subtraction, and test for zero. -/
theorem exercise_162 : Statement 162 := by
  -- exercise 162: statement only, proof deferred
  sorry

/-- aPToP Exercise 163: (cube test) Write a program to determine if a given natural number is a cube without -/
theorem exercise_163 : Statement 163 := by
  -- exercise 163: statement only, proof deferred
  sorry

/-- aPToP Exercise 164: ( mod 2 ) Let n be a natural variable. The problem to reduce n modulo 2 can be -/
theorem exercise_164 : Statement 164 := by
  -- exercise 164: statement only, proof deferred
  sorry

/-- aPToP Exercise 165: ( mod 4 ) Let n be a natural variable. Here is a re nement. -/
theorem exercise_165 : Statement 165 := by
  -- exercise 165: statement only, proof deferred
  sorry

/-- aPToP Exercise 166: Let n be a natural variable, and let b be a binary variable. Write a program to -/
theorem exercise_166 : Statement 166 := by
  -- exercise 166: statement only, proof deferred
  sorry

/-- aPToP Exercise 167: Express formally that speci cation R is satis ed by any number (including 0 ) of -/
theorem exercise_167 : Statement 167 := by
  -- exercise 167: statement only, proof deferred
  sorry

/-- aPToP Exercise 168: (fast mod 2 ) Let n and p be natural variables. The problem to reduce n modulo 2 -/
theorem exercise_168 : Statement 168 := by
  -- exercise 168: statement only, proof deferred
  sorry

/-- aPToP Exercise 169: Let n and d be nat variables. Here is a re nement. -/
theorem exercise_169 : Statement 169 := by
  -- exercise 169: statement only, proof deferred
  sorry

/-- aPToP Exercise 170: Let s and n be nat variables. Here is a re nement. -/
theorem exercise_170 : Statement 170 := by
  -- exercise 170: statement only, proof deferred
  sorry

/-- aPToP Exercise 171: (termination) Each of the following formulas attempts to say that speci cation S -/
theorem exercise_171 : Statement 171 := by
  -- exercise 171: statement only, proof deferred
  sorry

/-- **Exercise 172** (maximum item): the existing segment-concurrent
refinement, including its exact logarithmic time. The recursive calls are
specifications, as in `ListConc.findmax_refines`; this does not assert a
separate executable implementation. -/
theorem exercise_172 (i j : ℕ) :
    Refines (Aptop.Concurrency.ListConc.findmax i j)
      (cond (fun _ => j - i = 1) ok
        (seq Aptop.Concurrency.ListConc.tick
          (seq (Aptop.Concurrency.ListConc.parSeg i
            (Aptop.Concurrency.ListConc.mid i j) j
            (Aptop.Concurrency.ListConc.findmax i (Aptop.Concurrency.ListConc.mid i j))
            (Aptop.Concurrency.ListConc.findmax (Aptop.Concurrency.ListConc.mid i j) j))
            (Aptop.Concurrency.ListConc.assignItem i fun s =>
              max (s.L i) (s.L (Aptop.Concurrency.ListConc.mid i j)))))) :=
  Aptop.Concurrency.ListConc.findmax_refines i j

/-- aPToP Exercise 173: (list comparison) Using item comparison but not list comparison, write a program to -/
theorem exercise_173 : Statement 173 := by
  -- exercise 173: statement only, proof deferred
  sorry

/-- **Exercise 174** (list summation): initialization followed by the
expanded recursive refinement. `B` remains the recursive specification;
its integer index bounds are explicit in `ListSummation.B`, matching the
existing development's account of the book's implicit bounds. -/
theorem exercise_174 (L : HList ℤ) :
    Refines (ListSummation.A L)
      (seq (assign ListSummation.SV.s fun _ => 0)
        (seq (assign ListSummation.SV.n fun _ => 0)
          (cond (fun st => st ListSummation.SV.n = ListSummation.len L) ok
            (seq (assign ListSummation.SV.s fun st =>
                st ListSummation.SV.s + L.at (st ListSummation.SV.n).toNat)
              (seq (assign ListSummation.SV.n fun st => st ListSummation.SV.n + 1)
                (ListSummation.B L)))))) :=
  ListSummation.refine_A_expanded L

/-- aPToP Exercise 175: (alternating sum) Write a program to nd the alternating sum L 0 – L 1 + L 2 – L 3 + ... -/
theorem exercise_175 : Statement 175 := by
  -- exercise 175: statement only, proof deferred
  sorry

/-- aPToP Exercise 176: Let L be a variable, L: [*int] . Write a program that changes all the negative items of L -/
theorem exercise_176 : Statement 176 := by
  -- exercise 176: statement only, proof deferred
  sorry

/-- aPToP Exercise 177: (combinations) Write a program to nd the number of ways to partition a+b things into -/
theorem exercise_177 : Statement 177 := by
  -- exercise 177: statement only, proof deferred
  sorry

/-- aPToP Exercise 178: (polynomial) You are given n: nat , c: n*rat , x: rat and variable y: rat . c is a string of -/
theorem exercise_178 : Statement 178 := by
  -- exercise 178: statement only, proof deferred
  sorry

/-- aPToP Exercise 179: √ (binary exponentiation) Given natural variables x and y , write a program for y = 2x
Already has a formal development elsewhere in `Aptop/` (Exercise 179). -/
theorem exercise_179 : Statement 179 := by
  -- exercise 179: statement only, proof deferred
  sorry

/-- aPToP Exercise 180: √ (fast exponentiation) Given rational variables x and z and natural variable y , write a
Already has a formal development elsewhere in `Aptop/` (Exercise 180). -/
theorem exercise_180 : Statement 180 := by
  -- exercise 180: statement only, proof deferred
  sorry

/-- aPToP Exercise 181: (multiplication table) Given n: nat and variable M: [*[*nat]] , write a program to -/
theorem exercise_181 : Statement 181 := by
  -- exercise 181: statement only, proof deferred
  sorry

/-- aPToP Exercise 182: (Pascal's triangle) Given n: nat and variable P: [*[*nat]] , write a program to assign to -/
theorem exercise_182 : Statement 182 := by
  -- exercise 182: statement only, proof deferred
  sorry

/-- aPToP Exercise 183: Write a program to nd the smallest power of 2 that is bigger than or equal to a given -/
theorem exercise_183 : Statement 183 := by
  -- exercise 183: statement only, proof deferred
  sorry

/-- aPToP Exercise 184: Let L be a list-of-integers state variable (program variable) L: [*int] . Formalize the -/
theorem exercise_184 : Statement 184 := by
  -- exercise 184: statement only, proof deferred
  sorry

/-- aPToP Exercise 185: (sort test) Write a program to assign a binary variable to indicate whether a given list is -/
theorem exercise_185 : Statement 185 := by
  -- exercise 185: statement only, proof deferred
  sorry

/-- aPToP Exercise 186: √ (linear search) Write a program to nd the rst occurrence of a given item in a given list.
Already has a formal development elsewhere in `Aptop/` (Exercise 186). -/
theorem exercise_186 : Statement 186 := by
  -- exercise 186: statement only, proof deferred
  sorry

/-- aPToP Exercise 187: √ (binary search) Write a program to nd a given item in a given nonempty sorted list. The
Already has a formal development elsewhere in `Aptop/` (Exercise 187). -/
theorem exercise_187 : Statement 187 := by
  -- exercise 187: statement only, proof deferred
  sorry

/-- aPToP Exercise 188: (binary search again) The problem is binary search (Exercise 187), but each iteration -/
theorem exercise_188 : Statement 188 := by
  -- exercise 188: statement only, proof deferred
  sorry

/-- aPToP Exercise 189: (ternary search) The problem is similar to binary search (Exercise 187). The strategy -/
theorem exercise_189 : Statement 189 := by
  -- exercise 189: statement only, proof deferred
  sorry

/-- aPToP Exercise 190: (approximate search) Given a nonempty sorted list of numbers and a number, write a -/
theorem exercise_190 : Statement 190 := by
  -- exercise 190: statement only, proof deferred
  sorry

/-- aPToP Exercise 191: √ (two-dimensional search) Write a program to nd a given item in a given 2-dimensional
Already has a formal development elsewhere in `Aptop/` (Exercise 191). -/
theorem exercise_191 : Statement 191 := by
  -- exercise 191: statement only, proof deferred
  sorry

/-- aPToP Exercise 192: (sorted two-dimensional search) Write a program to nd a given item in a given 2- -/
theorem exercise_192 : Statement 192 := by
  -- exercise 192: statement only, proof deferred
  sorry

/-- aPToP Exercise 193: (sorted two-dimensional count) Write a program to count the number of occurrences of a -/
theorem exercise_193 : Statement 193 := by
  -- exercise 193: statement only, proof deferred
  sorry

/-- aPToP Exercise 194: (pattern search) Let subject and pattern be two texts. Write a program to do the -/
theorem exercise_194 : Statement 194 := by
  -- exercise 194: statement only, proof deferred
  sorry

/-- aPToP Exercise 195: ( xed point) Let L be a nonempty sorted list of different integers. Write a program to -/
theorem exercise_195 : Statement 195 := by
  -- exercise 195: statement only, proof deferred
  sorry

/-- aPToP Exercise 196: (earliest meeting time) Write a program to nd the earliest meeting time acceptable to -/
theorem exercise_196 : Statement 196 := by
  -- exercise 196: statement only, proof deferred
  sorry

/-- aPToP Exercise 197: (all present) Given a natural number and a list of natural numbers, write a program to -/
theorem exercise_197 : Statement 197 := by
  -- exercise 197: statement only, proof deferred
  sorry

/-- aPToP Exercise 198: (missing number) You are given an unsorted list of length n whose items are the -/
theorem exercise_198 : Statement 198 := by
  -- exercise 198: statement only, proof deferred
  sorry

/-- aPToP Exercise 199: (duplicate)Write a program to nd whether a given nonempty list has any duplicate items. -/
theorem exercise_199 : Statement 199 := by
  -- exercise 199: statement only, proof deferred
  sorry

/-- aPToP Exercise 200: (item count) Write a program to nd the number of occurrences of a given item in a -/
theorem exercise_200 : Statement 200 := by
  -- exercise 200: statement only, proof deferred
  sorry

/-- aPToP Exercise 201: (duplicate count) Write a program to nd how many items are duplicates (repeats) of -/
theorem exercise_201 : Statement 201 := by
  -- exercise 201: statement only, proof deferred
  sorry

/-- aPToP Exercise 202: (space-free subtext) Given a text, write a program to nd the longest subtext that does -/
theorem exercise_202 : Statement 202 := by
  -- exercise 202: statement only, proof deferred
  sorry

/-- aPToP Exercise 203: (merge) Given two sorted lists, write a program to merge them into one sorted list. -/
theorem exercise_203 : Statement 203 := by
  -- exercise 203: statement only, proof deferred
  sorry

/-- aPToP Exercise 204: (text length) You are given a text (string of characters) that begins with zero or more -/
theorem exercise_204 : Statement 204 := by
  -- exercise 204: statement only, proof deferred
  sorry

/-- aPToP Exercise 205: (ordered pair search) Given a list of at least two items whose rst item is less than or -/
theorem exercise_205 : Statement 205 := by
  -- exercise 205: statement only, proof deferred
  sorry

/-- aPToP Exercise 206: (convex equal pair) A list of numbers is convex if its length is at least 2 , and every item -/
theorem exercise_206 : Statement 206 := by
  -- exercise 206: statement only, proof deferred
  sorry

/-- aPToP Exercise 207: De ne a partial order « on pairs of integers as follows: -/
theorem exercise_207 : Statement 207 := by
  -- exercise 207: statement only, proof deferred
  sorry

/-- aPToP Exercise 208: ( n sort) Given a list L such that L (☐L) = ☐L , write a program to sort L in linear -/
theorem exercise_208 : Statement 208 := by
  -- exercise 208: statement only, proof deferred
  sorry

/-- aPToP Exercise 209: √ ( n2 sort) Write a program to sort a list. Execution time should be at most n2 where n
Already has a formal development elsewhere in `Aptop/` (Exercise 209). -/
theorem exercise_209 : Statement 209 := by
  -- exercise 209: statement only, proof deferred
  sorry

/-- aPToP Exercise 210: ( n × log n sort) Write a program to sort a list. Execution time should be at most n × log n -/
theorem exercise_210 : Statement 210 := by
  -- exercise 210: statement only, proof deferred
  sorry

/-- aPToP Exercise 211: (reverse) Write a program to reverse the order of the items of a list. -/
theorem exercise_211 : Statement 211 := by
  -- exercise 211: statement only, proof deferred
  sorry

/-- aPToP Exercise 212: (next sorted list) Given a nonempty sorted list of naturals, write a program to nd the -/
theorem exercise_212 : Statement 212 := by
  -- exercise 212: statement only, proof deferred
  sorry

/-- aPToP Exercise 213: (next combination) You are given a sorted list of m different numbers, all in the range -/
theorem exercise_213 : Statement 213 := by
  -- exercise 213: statement only, proof deferred
  sorry

/-- aPToP Exercise 214: (next permutation) You are given a list of the numbers 0,..n in some order. Write a -/
theorem exercise_214 : Statement 214 := by
  -- exercise 214: statement only, proof deferred
  sorry

/-- aPToP Exercise 215: (permutation inverse) You are given a list variable P of different items in ☐P . Write a -/
theorem exercise_215 : Statement 215 := by
  -- exercise 215: statement only, proof deferred
  sorry

/-- aPToP Exercise 216: (diagonal) Some points are arranged around the perimeter of a circle. The distance from -/
theorem exercise_216 : Statement 216 := by
  -- exercise 216: statement only, proof deferred
  sorry

/-- aPToP Exercise 217: (idempotent permutation) You are given a list variable L of items in ☐L (not -/
theorem exercise_217 : Statement 217 := by
  -- exercise 217: statement only, proof deferred
  sorry

/-- aPToP Exercise 218: (local minimum) You are given a list L of at least 3 numbers such that L 0 ≥ L 1 and -/
theorem exercise_218 : Statement 218 := by
  -- exercise 218: statement only, proof deferred
  sorry

/-- aPToP Exercise 219: (natural division) The natural quotient of natural n and positive integer p is the natural -/
theorem exercise_219 : Statement 219 := by
  -- exercise 219: statement only, proof deferred
  sorry

/-- aPToP Exercise 220: (remainder) Write a program to nd the remainder after natural division (Exercise 219), -/
theorem exercise_220 : Statement 220 := by
  -- exercise 220: statement only, proof deferred
  sorry

/-- aPToP Exercise 221: (natural binary logarithm) The natural binary logarithm of a positive integer p is the -/
theorem exercise_221 : Statement 221 := by
  -- exercise 221: statement only, proof deferred
  sorry

/-- aPToP Exercise 222: (natural square root) The natural square root of a natural number n is the natural -/
theorem exercise_222 : Statement 222 := by
  -- exercise 222: statement only, proof deferred
  sorry

/-- aPToP Exercise 223: (factor count) Write a program to nd the number of distinct factors (not necessarily -/
theorem exercise_223 : Statement 223 := by
  -- exercise 223: statement only, proof deferred
  sorry

/-- aPToP Exercise 224: (Fermat's last program) Given natural c , write a program to nd the number of -/
theorem exercise_224 : Statement 224 := by
  -- exercise 224: statement only, proof deferred
  sorry

/-- aPToP Exercise 225: ( atten) Write a program to atten a list. The result is a new list just like the old one but -/
theorem exercise_225 : Statement 225 := by
  -- exercise 225: statement only, proof deferred
  sorry

/-- aPToP Exercise 226: (minimum sum segment) Given a list of integers, possibly including negatives, write a -/
theorem exercise_226 : Statement 226 := by
  -- exercise 226: statement only, proof deferred
  sorry

/-- aPToP Exercise 227: (maximum product segment) Given a list of integers, possibly including negatives, write -/
theorem exercise_227 : Statement 227 := by
  -- exercise 227: statement only, proof deferred
  sorry

/-- aPToP Exercise 228: (segment sum count) -/
theorem exercise_228 : Statement 228 := by
  -- exercise 228: statement only, proof deferred
  sorry

/-- aPToP Exercise 229: (longest sorted sublist) Write a program to nd the length of a longest sorted sublist of a -/
theorem exercise_229 : Statement 229 := by
  -- exercise 229: statement only, proof deferred
  sorry

/-- aPToP Exercise 230: (almost sorted segment) An almost sorted list is a list in which at most one adjacent pair -/
theorem exercise_230 : Statement 230 := by
  -- exercise 230: statement only, proof deferred
  sorry

/-- aPToP Exercise 231: (longest plateau) You are given a nonempty sorted list of numbers. A plateau is a -/
theorem exercise_231 : Statement 231 := by
  -- exercise 231: statement only, proof deferred
  sorry

/-- aPToP Exercise 232: (longest smooth segment) In a list of integers, a smooth segment is a sublist of -/
theorem exercise_232 : Statement 232 := by
  -- exercise 232: statement only, proof deferred
  sorry

/-- aPToP Exercise 233: (longest balanced segment) Given a list of binary values, write a program to nd a -/
theorem exercise_233 : Statement 233 := by
  -- exercise 233: statement only, proof deferred
  sorry

/-- aPToP Exercise 234: (longest palindrome) A palindrome is a list that equals its reverse. Write a program to -/
theorem exercise_234 : Statement 234 := by
  -- exercise 234: statement only, proof deferred
  sorry

/-- aPToP Exercise 235: (greatest subsequence) Given a list, write a program to nd the sublist that is largest -/
theorem exercise_235 : Statement 235 := by
  -- exercise 235: statement only, proof deferred
  sorry

/-- aPToP Exercise 236: Given a list whose items are all 0 , 1 , or 2 , write a program -/
theorem exercise_236 : Statement 236 := by
  -- exercise 236: statement only, proof deferred
  sorry

/-- aPToP Exercise 237: (heads and tails) Let L be a list of positive integers. Write a program to nd the number -/
theorem exercise_237 : Statement 237 := by
  -- exercise 237: statement only, proof deferred
  sorry

/-- aPToP Exercise 238: (pivot) You are given a nonempty list of positive numbers. Write a program to nd the -/
theorem exercise_238 : Statement 238 := by
  -- exercise 238: statement only, proof deferred
  sorry

/-- aPToP Exercise 239: Let L and M be sorted lists of numbers. Write a program to nd the number of pairs of -/
theorem exercise_239 : Statement 239 := by
  -- exercise 239: statement only, proof deferred
  sorry

/-- aPToP Exercise 240: (minimum difference) Given two nonempty sorted lists of numbers, write a program to -/
theorem exercise_240 : Statement 240 := by
  -- exercise 240: statement only, proof deferred
  sorry

/-- aPToP Exercise 241: (earliest quitter) In a nonempty list nd the rst item that is not repeated later. In list -/
theorem exercise_241 : Statement 241 := by
  -- exercise 241: statement only, proof deferred
  sorry

/-- aPToP Exercise 242: (interval union) A collection of intervals along a real number line is given by the list of -/
theorem exercise_242 : Statement 242 := by
  -- exercise 242: statement only, proof deferred
  sorry

/-- aPToP Exercise 243: (bit sum) Write a program to nd the number of ones in the binary representation of a -/
theorem exercise_243 : Statement 243 := by
  -- exercise 243: statement only, proof deferred
  sorry

/-- aPToP Exercise 244: (digit sum) Write a program to nd the sum of the digits in the decimal representation of -/
theorem exercise_244 : Statement 244 := by
  -- exercise 244: statement only, proof deferred
  sorry

/-- aPToP Exercise 245: (parity check) Write a program to nd whether the number of ones in the binary -/
theorem exercise_245 : Statement 245 := by
  -- exercise 245: statement only, proof deferred
  sorry

/-- aPToP Exercise 246: Given two natural numbers s and p , write a program to nd four natural numbers a , -/
theorem exercise_246 : Statement 246 := by
  -- exercise 246: statement only, proof deferred
  sorry

/-- aPToP Exercise 247: Given three natural numbers n , s , and p , write a program to nd a list of length n of -/
theorem exercise_247 : Statement 247 := by
  -- exercise 247: statement only, proof deferred
  sorry

/-- aPToP Exercise 248: (transitive closure) A relation R: (0,..n)→(0,..n)→bin can be represented by a square -/
theorem exercise_248 : Statement 248 := by
  -- exercise 248: statement only, proof deferred
  sorry

/-- aPToP Exercise 249: (reachability) You are given a nite bunch of places; and a successor function S on -/
theorem exercise_249 : Statement 249 := by
  -- exercise 249: statement only, proof deferred
  sorry

/-- aPToP Exercise 250: (shortest path) You are given a square extended-rational array in which item i j represents -/
theorem exercise_250 : Statement 250 := by
  -- exercise 250: statement only, proof deferred
  sorry

/-- aPToP Exercise 251: (inversion count) Given a list, write a program to nd how many pairs of items (not -/
theorem exercise_251 : Statement 251 := by
  -- exercise 251: statement only, proof deferred
  sorry

/-- aPToP Exercise 252: (McCarthy's 91 problem) Let i be an integer variable. Let -/
theorem exercise_252 : Statement 252 := by
  -- exercise 252: statement only, proof deferred
  sorry

/-- aPToP Exercise 253: (Ackermann) Function ack of two natural variables is de ned as follows. -/
theorem exercise_253 : Statement 253 := by
  -- exercise 253: statement only, proof deferred
  sorry

/-- aPToP Exercise 254: (alternate Ackermann) For each of the following functions f , re ne n:= f m n , nd a -/
theorem exercise_254 : Statement 254 := by
  -- exercise 254: statement only, proof deferred
  sorry

/-- aPToP Exercise 255: √ (Collatz) Let n be a natural variable. It is easy to prove
Already has a formal development elsewhere in `Aptop/` (Exercise 255). -/
theorem exercise_255 : Statement 255 := by
  -- exercise 255: statement only, proof deferred
  sorry

/-- aPToP Exercise 256: √ (Fibonacci) The Fibonacci numbers b n are de ned as follows.
Already has a formal development elsewhere in `Aptop/` (Exercise 256). -/
theorem exercise_256 : Statement 256 := by
  -- exercise 256: statement only, proof deferred
  sorry

/-- aPToP Exercise 257: (Fibolucci) Let a and b be integers. Then the Fibolucci numbers for a and b are -/
theorem exercise_257 : Statement 257 := by
  -- exercise 257: statement only, proof deferred
  sorry

/-- aPToP Exercise 258: Let n be a natural variable. Add time according to the recursive measure, and nd the -/
theorem exercise_258 : Statement 258 := by
  -- exercise 258: statement only, proof deferred
  sorry

/-- aPToP Exercise 259: (arithmetic) Let us represent a natural number as a string of naturals, each in the range -/
theorem exercise_259 : Statement 259 := by
  -- exercise 259: statement only, proof deferred
  sorry

/-- aPToP Exercise 260: (machine multiplication) Given two natural numbers, write a program to nd their -/
theorem exercise_260 : Statement 260 := by
  -- exercise 260: statement only, proof deferred
  sorry

/-- aPToP Exercise 261: (machine division) Given two natural numbers, write a program to nd their quotient -/
theorem exercise_261 : Statement 261 := by
  -- exercise 261: statement only, proof deferred
  sorry

/-- aPToP Exercise 262: (machine squaring) Given a natural number, write a program to nd its square using only -/
theorem exercise_262 : Statement 262 := by
  -- exercise 262: statement only, proof deferred
  sorry

/-- aPToP Exercise 263: Given a list of roots of a polynomial, write a program to nd the list of coef cients. -/
theorem exercise_263 : Statement 263 := by
  -- exercise 263: statement only, proof deferred
  sorry

/-- aPToP Exercise 264: (edit distance) Given two lists, write a program to nd the minimum number of item -/
theorem exercise_264 : Statement 264 := by
  -- exercise 264: statement only, proof deferred
  sorry

/-- aPToP Exercise 265: (ultimately periodic sequence) You are given function f: int→int such that the sequence -/
theorem exercise_265 : Statement 265 := by
  -- exercise 265: statement only, proof deferred
  sorry

/-- aPToP Exercise 266: (partitions) A list of positive integers is called a partition of natural number n if the sum -/
theorem exercise_266 : Statement 266 := by
  -- exercise 266: statement only, proof deferred
  sorry

/-- aPToP Exercise 267: (P-list) Given a nonempty list S of natural numbers, de ne a P-list as a nonempty list P -/
theorem exercise_267 : Statement 267 := by
  -- exercise 267: statement only, proof deferred
  sorry

/-- aPToP Exercise 268: (J-list) For natural number n , a J-list of order n is a list of 2×n naturals in which each -/
theorem exercise_268 : Statement 268 := by
  -- exercise 268: statement only, proof deferred
  sorry

/-- aPToP Exercise 269: (diminished J-list) For positive integer n , a diminished J-list of order n is a list of -/
theorem exercise_269 : Statement 269 := by
  -- exercise 269: statement only, proof deferred
  sorry

/-- aPToP Exercise 270: (greatest common divisor) Write a program to nd the greatest common divisor of -/
theorem exercise_270 : Statement 270 := by
  -- exercise 270: statement only, proof deferred
  sorry

/-- aPToP Exercise 271: (least common multiple) Given two positive integers, write a program to nd their least -/
theorem exercise_271 : Statement 271 := by
  -- exercise 271: statement only, proof deferred
  sorry

/-- aPToP Exercise 272: (common items) Let A be a sorted list of different integers. Let B be another such list. -/
theorem exercise_272 : Statement 272 := by
  -- exercise 272: statement only, proof deferred
  sorry

/-- aPToP Exercise 273: (unique items) Let A be a sorted list of different integers. Let B be another such list. -/
theorem exercise_273 : Statement 273 := by
  -- exercise 273: statement only, proof deferred
  sorry

/-- aPToP Exercise 274: (smallest common item) Given two sorted lists having at least one item in common, -/
theorem exercise_274 : Statement 274 := by
  -- exercise 274: statement only, proof deferred
  sorry

/-- aPToP Exercise 275: (longest common pre x) A natural number can be written as a string of decimal digits -/
theorem exercise_275 : Statement 275 := by
  -- exercise 275: statement only, proof deferred
  sorry

/-- aPToP Exercise 276: (museum) You are given natural n , rationals s and f (start and nish), and lists -/
theorem exercise_276 : Statement 276 := by
  -- exercise 276: statement only, proof deferred
  sorry

/-- aPToP Exercise 277: Given three sorted lists having at least one item common to all three, write a program to -/
theorem exercise_277 : Statement 277 := by
  -- exercise 277: statement only, proof deferred
  sorry

/-- aPToP Exercise 278: (shift test) You are given two in nitely long lists A and B . The items can be compared -/
theorem exercise_278 : Statement 278 := by
  -- exercise 278: statement only, proof deferred
  sorry

/-- aPToP Exercise 279: (rotation test) Given two lists, write a program to determine if one list is a rotation of the -/
theorem exercise_279 : Statement 279 := by
  -- exercise 279: statement only, proof deferred
  sorry

/-- aPToP Exercise 280: (smallest rotation) Given a text variable, write a program to reassign it to its -/
theorem exercise_280 : Statement 280 := by
  -- exercise 280: statement only, proof deferred
  sorry

/-- aPToP Exercise 281: You are given a list variable L assigned a nonempty list. All changes to L must be via -/
theorem exercise_281 : Statement 281 := by
  -- exercise 281: statement only, proof deferred
  sorry

/-- aPToP Exercise 282: Let n and p be natural variables. Write a program to solve -/
theorem exercise_282 : Statement 282 := by
  -- exercise 282: statement only, proof deferred
  sorry

/-- aPToP Exercise 283: (largest true square) Write a program to nd, within a two-dimensional binary array, a -/
theorem exercise_283 : Statement 283 := by
  -- exercise 283: statement only, proof deferred
  sorry

/-- aPToP Exercise 284: (greatest square under a histogram) You are given a histogram in the form of a list H of -/
theorem exercise_284 : Statement 284 := by
  -- exercise 284: statement only, proof deferred
  sorry

/-- aPToP Exercise 285: (Dutch national ag) Given a variable -/
theorem exercise_285 : Statement 285 := by
  -- exercise 285: statement only, proof deferred
  sorry

/-- aPToP Exercise 286: (long texts) A particular computer has a hardware representation for texts of length n -/
theorem exercise_286 : Statement 286 := by
  -- exercise 286: statement only, proof deferred
  sorry

/-- aPToP Exercise 287: (fast string searching) -/
theorem exercise_287 : Statement 287 := by
  -- exercise 287: statement only, proof deferred
  sorry

/-- aPToP Exercise 288: (coin weights) You are given some coins, all of which have a standard weight except -/
theorem exercise_288 : Statement 288 := by
  -- exercise 288: statement only, proof deferred
  sorry

/-- aPToP Exercise 289: (squash) Let L be a list variable assigned a nonempty list. Reassign it so that any run of -/
theorem exercise_289 : Statement 289 := by
  -- exercise 289: statement only, proof deferred
  sorry

/-- aPToP Exercise 290: Let x be a nat variable. In the re nement -/
theorem exercise_290 : Statement 290 := by
  -- exercise 290: statement only, proof deferred
  sorry

/-- aPToP Exercise 291: (factorial space) We can compute x:= n! (factorial) as follows. -/
theorem exercise_291 : Statement 291 := by
  -- exercise 291: statement only, proof deferred
  sorry

/-- aPToP Exercise 292: Let k be a natural constant, and let x and n be natural variables. Suppose one unit of -/
theorem exercise_292 : Statement 292 := by
  -- exercise 292: statement only, proof deferred
  sorry

/-- aPToP Exercise 293: (Towers of Hanoi) There are 3 towers and n disks. The disks are graduated in size;
Already has a formal development elsewhere in `Aptop/` (Exercise 293). -/
theorem exercise_293 : Statement 293 := by
  -- exercise 293: statement only, proof deferred
  sorry

/-- aPToP Exercise 294: Let n be a natural variable. Find the average space occupied by the execution of -/
theorem exercise_294 : Statement 294 := by
  -- exercise 294: statement only, proof deferred
  sorry

/-- aPToP Exercise 295: Let P and Q be speci cations. Let A be an assertion and let A be the same as A but -/
theorem exercise_295 : Statement 295 := by
  -- exercise 295: statement only, proof deferred
  sorry

/-- aPToP Exercise 296: Let S be a speci cation. Let A be an assertion and let A be the same as A but with -/
theorem exercise_296 : Statement 296 := by
  -- exercise 296: statement only, proof deferred
  sorry

/-- aPToP Exercise 297: Let x , y , and z be real variables. In what circumstances is the execution of -/
theorem exercise_297 : Statement 297 := by
  -- exercise 297: statement only, proof deferred
  sorry

/-- aPToP Exercise 298: √ In one integer variable x , -/
theorem exercise_298 : Statement 298 := by
  -- exercise 298: statement only, proof deferred
  sorry

/-- aPToP Exercise 299: Prove -/
theorem exercise_299 : Statement 299 := by
  -- exercise 299: statement only, proof deferred
  sorry

/-- aPToP Exercise 300: Let all variables be integer except L is a list of integers. What is the exact precondition -/
theorem exercise_300 : Statement 300 := by
  -- exercise 300: statement only, proof deferred
  sorry

/-- aPToP Exercise 301: For what exact precondition and exact postcondition does the following assignment move
Already has a formal development elsewhere in `Aptop/` (Exercise 301). -/
theorem exercise_301 : Statement 301 := by
  -- exercise 301: statement only, proof deferred
  sorry

/-- aPToP Exercise 302: For what exact precondition and exact postcondition does the following assignment move -/
theorem exercise_302 : Statement 302 := by
  -- exercise 302: statement only, proof deferred
  sorry

/-- aPToP Exercise 303: Let x be an integer state variable, and there are no other state variables. -/
theorem exercise_303 : Statement 303 := by
  -- exercise 303: statement only, proof deferred
  sorry

/-- aPToP Exercise 304: Prove
Already has a formal development elsewhere in `Aptop/` (Exercise 304). -/
theorem exercise_304 : Statement 304 := by
  -- exercise 304: statement only, proof deferred
  sorry

/-- aPToP Exercise 305: (weakest prespeci cation, weakest postspeci cation) Given speci cations P and Q , -/
theorem exercise_305 : Statement 305 := by
  -- exercise 305: statement only, proof deferred
  sorry

end Aptop.Exercises.Ch4

/-!
# Exercises — Program Theory

Exercise 122 is proved here; 172 and 174 expose the existing recursive
refinements as concrete theorems. The calculation proofs listed above are
checked in `Aptop.Exercises.Calc`. All other entries remain statement-only
inventory stubs with explicit deferred-proof markers.
-/

