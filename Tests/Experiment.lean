/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Experiment.Meaning

/-!
# Tests: `design-of-experiments`, what a plan of tests can estimate

Known plans: the full factorial of 3 factors, the fractional plans of 7 factors in 8 tests
(resolution III), 4 in 8 (IV) and 5 in 16 (V), and the plan of Plackett and Burman of 11 factors in
12 tests, whose aliases are thirds. Then effects that cannot be estimated, centre points, wrong and
malformed certificates. Checked when `Tests` is built.
-/

open Englib Experiment

namespace Englib.Tests.Experiment

/-- The full plan of `n` factors with two levels. -/
def full : Nat → List (List Rat)
  | 0 => [[]]
  | n + 1 => (full n).flatMap fun x => [x ++ [-1], x ++ [1]]
/-- The full plan of `n` factors, with more factors equal to products of them. -/
def frac (n : Nat) (gens : List (List Nat)) : Array (List Rat) :=
  ((full n).map fun x => x ++ gens.map fun g => (g.map fun j => x.getD j 0).foldr (· * ·) 1).toArray
/-- All products of at most `r` factors. -/
def upTo (k r : Nat) : Array Term :=
  ((List.range (2 ^ k)).map fun c => (List.range k).map fun j => c / 2 ^ j % 2).toArray.filter
    fun t => t.sum ≤ r
/-- The plan with everything said of it computed. -/
def plan (k : Nat) (tests : Array (List Rat)) (model neglected : Array Term)
    (clear : List (Nat × Nat) := []) (R : Nat := 0) : Problem :=
  let P : Problem :=
    { k, tests, model, neglected, effects := findEffects tests model neglected, clear,
      resolution := none }
  if R = 0 then P else { P with resolution := some (R, (P.unbalanced R).getD []) }
/-- The checked products of two factors. -/
def two (k : Nat) : Array Term := (upTo k 2).filter fun t => t.sum = 2
/-- The aliases of the effect `a`. -/
def aliasesOf (P : Problem) (a : Nat) : List (Rat × Term) :=
  match P.effects.getD a default with
  | .estimated _ _ _ al => (al.toList.zip P.neglected.toList).filter (·.1 ≠ 0)
  | .confused _ => []
/-- The variance of the effect `a`. -/
def varianceOf (P : Problem) (a : Nat) : Option Rat :=
  match P.effects.getD a default with
  | .estimated _ _ v _ => some v
  | .confused _ => none

/- The full plan of 3 factors: everything, each with variance 1/8. -/
def f3 : Problem := plan 3 (frac 3 []) (upTo 3 3) #[]
#guard f3.check && (List.range 8).all fun a => varianceOf f3 a == some (1 / 8)

/- 7 factors in 8 tests, D = AB, E = AC, F = BC, G = ABC: resolution III. The aliases of A among the
products of two are BD, CE and FG, as the tables give. -/
def f7 : Problem := plan 7 (frac 3 [[0, 1], [0, 2], [1, 2], [0, 1, 2]]) (upTo 7 1) (two 7) [] 3
#guard f7.check && f7.model.getD 1 [] == [1, 0, 0, 0, 0, 0, 0]
#guard (aliasesOf f7 1).map (·.2) == [[0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 1]] && (aliasesOf f7 1).all fun x => x.1 == 1
#guard (List.range 7).all fun a => (aliasesOf f7 (a + 1)).length == 3
/- Every product of two factors is confused with exactly one main effect: 21 = 7 * 3. -/
#guard f7.notClear 1 2 == some [0, 1] && f7.notClear 0 2 == none
#guard !{ f7 with clear := [(1, 2)] }.check && { f7 with clear := [(0, 2), (0, 1)] }.check
#guard !{ f7 with resolution := some (4, [0, 1, 2, 6]) }.check
#guard !{ f7 with resolution := some (2, [0, 1]) }.check

/- 4 factors in 8 tests, D = ABC: resolution IV, main effects clear of products of two. -/
def f4 : Problem := plan 4 (frac 3 [[0, 1, 2]]) (upTo 4 1) (two 4) [(1, 2), (0, 2), (0, 3)] 4
#guard f4.check && f4.notClear 1 3 == some [0, 1, 2]
/- The products of two are confused in pairs: AB = CD. -/
#guard !(plan 4 (frac 3 [[0, 1, 2]]) (upTo 4 2) #[] [(2, 2)]).check
#guard (varianceOf (plan 4 (frac 3 [[0, 1, 2]]) (upTo 4 2) #[]) 1) == some (1 / 8)
#guard (plan 4 (frac 3 [[0, 1, 2]]) (upTo 4 2) #[]).check

/- 5 factors in 16 tests, E = ABCD: resolution V, two-factor products clear of each other. -/
def f5 : Problem := plan 5 (frac 4 [[0, 1, 2, 3]]) (upTo 5 2) #[] [(1, 2), (2, 2), (1, 3)] 5
#guard f5.check && (f5.notClear 2 3).isSome

/- Known resolutions of the usual plans, by factors and tests (e-Handbook, table 5.3.3.4.7). -/
#guard (plan 5 (frac 3 [[0, 1], [0, 2]]) (upTo 5 1) #[] [] 3).check
#guard (plan 6 (frac 3 [[0, 1], [0, 2], [1, 2]]) (upTo 6 1) #[] [] 3).check
#guard (plan 6 (frac 4 [[0, 1, 2], [1, 2, 3]]) (upTo 6 1) #[] [(1, 2)] 4).check
#guard (plan 7 (frac 4 [[0, 1, 2], [1, 2, 3], [0, 2, 3]]) (upTo 7 1) #[] [(1, 2)] 4).check
#guard (plan 8 (frac 4 [[1, 2, 3], [0, 2, 3], [0, 1, 2], [0, 1, 3]]) (upTo 8 1) #[]
  [(1, 2)] 4).check
#guard (plan 6 (frac 5 [[0, 1, 2, 3, 4]]) (upTo 6 2) #[] [(2, 2)] 6).check
#guard (plan 7 (frac 6 [[0, 1, 2, 3, 4, 5]]) (upTo 7 2) #[] [(2, 2)] 7).check

/- 8 factors in 32 tests, 6 = 345, 7 = 1245, 8 = 1235: the handbook (section 5.3.3.4.4) gives
resolution IV and, of the 28 products of two, 15 confused in 7 groups (34 = 56 = 78, 35 = 46,
36 = 45, 37 = 48, 38 = 47, 57 = 68, 58 = 67); the 13 that hold factor 1 or 2 are clear of the
others. -/
def h8 : Array (List Rat) := frac 5 [[2, 3, 4], [0, 1, 3, 4], [0, 1, 2, 4]]
#guard (plan 8 h8 (upTo 8 1) (two 8) [(1, 2)] 4).check
/-- The product of two factors, numbered from 1 as in the handbook. -/
def pr (i j : Nat) : Term := (List.range 8).map fun l => if l + 1 = i ∨ l + 1 = j then 1 else 0
def groups : List (List Term) := [[pr 3 4, pr 5 6, pr 7 8], [pr 3 5, pr 4 6], [pr 3 6, pr 4 5],
  [pr 3 7, pr 4 8], [pr 3 8, pr 4 7], [pr 5 7, pr 6 8], [pr 5 8, pr 6 7]]
/-- One of each group in the model, the others neglected. -/
def h8two : Problem :=
  let heads := (groups.filterMap (·.head?)) ++
    (two 8).toList.filter fun t => t.getD 0 0 = 1 || t.getD 1 0 = 1
  plan 8 h8 (upTo 8 1 ++ heads.toArray) ((two 8).filter fun t => !heads.contains t)
#guard h8two.check && h8two.model.size == 29 && h8two.neglected.size == 8
#guard (List.range 7).all fun g => aliasesOf h8two (9 + g) ==
  ((h8two.neglected.toList.filter ((groups.getD g []).contains ·)).map ((1 : Rat), ·))
#guard (List.range 13).all fun g => aliasesOf h8two (16 + g) == []

/- Plackett and Burman, 11 factors in 12 tests: main effects uncorrelated, and each product of two
adds a third of its size, with either sign, to the 9 main effects of the other factors. -/
def pb : Array (List Rat) :=
  let g : List Rat := [1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1]
  ((List.range 11).map fun i => (List.range 11).map fun j => g.getD ((j + 11 - i) % 11) 0).toArray
    |>.push (List.replicate 11 (-1))
def p12 : Problem := plan 11 pb (upTo 11 1) (two 11) [] 3
#guard p12.check && (List.range 12).all fun a => varianceOf p12 a == some (1 / 12)
#guard (List.range 11).all fun a => (aliasesOf p12 (a + 1)).length == 45 &&
  (aliasesOf p12 (a + 1)).all fun x => x.1 == 1 / 3 || x.1 == -1 / 3

/- Centre points: the sum of the quadratic effects can be found, each alone cannot. -/
def centre : Array (List Rat) := frac 2 [] ++ #[[0, 0], [0, 0]]
def q2 : Problem := plan 2 centre #[[0, 0], [1, 0], [0, 1], [2, 0], [0, 2]] #[[1, 1]]
#guard q2.check && varianceOf q2 3 == none && varianceOf q2 4 == none
#guard varianceOf q2 0 == some (1 / 2) && varianceOf q2 1 == some (1 / 4)
#guard (plan 2 centre #[[0, 0], [1, 0], [0, 1], [2, 0]] #[[0, 2]]).check
#guard aliasesOf (plan 2 centre #[[0, 0], [1, 0], [0, 1], [2, 0]] #[[0, 2]]) 3 == [(1, [0, 2])]
#guard !{ f4 with tests := f4.tests.push [0, 0, 0, 0] }.check

/- Levels that are not coded, and a plan without balance: the exact inverse is used. -/
def odd : Problem := plan 1 #[[10], [20], [40]] #[[0], [1]] #[[2]]
#guard odd.check && varianceOf odd 1 == some (3 / 1400) && aliasesOf odd 1 == [(360 / 7, [2])]

/- Nothing said may be changed. -/
#guard (List.range 8).all fun a => !{ f7 with effects := f7.effects.modify a fun
  | .estimated c w v al => .estimated c w (v + 1) al
  | e => e }.check
#guard (List.range 8).all fun a => !{ f7 with effects := f7.effects.modify a fun
  | .estimated c w v al => .estimated c w v (al.modify 3 (· + 1))
  | e => e }.check
#guard !{ q2 with effects := q2.effects.set! 0 (.confused #[1, 0, 0, 0, 0]) }.check
#guard !{ q2 with effects := q2.effects.set! 3 (.confused #[1, 0, 0, 0, 0]) }.check
#guard !{ f7 with effects := f7.effects.pop }.check

/-! ### Certificates -/

/-- The message of a refusal (empty if it passes). -/
def why (s : String) : String :=
  match Cert.verifyExperimentJson s with | .ok _ => "" | .error e => e
def passes (s : String) : Bool := why s == ""
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
/-- 3 factors in 4 tests, C = AB. -/
def cert (aliasesA : String) (rest : String) (varC : String := "\"variance\":0.25") : String :=
  "{\"kind\":\"design-of-experiments\",\"factors\":[\"A\",\"B\",\"C\"],\"tests\":[[-1,-1,1]," ++
  "[1,-1,-1],[-1,1,-1],[1,1,1]],\"model\":[{\"effect\":[],\"variance\":\"1/4\"},{\"effect\":" ++
  "[\"A\"],\"variance\":0.25,\"aliases\":[" ++ aliasesA ++ "]},{\"effect\":[\"C\"]," ++ varC ++
  ",\"aliases\":[{\"term\":[\"B\",\"A\"],\"times\":1}]}],\"neglected\":[[\"A\",\"B\"]," ++
  "[\"B\",\"C\"]]" ++ rest ++ "}"
def bc : String := "{\"term\":[\"B\",\"C\"],\"times\":1}"

#guard passes (cert bc "")
#guard passes (cert bc ",\"clear\":[{\"effects\":0,\"of\":2}],\"resolution\":3")
#guard mentions (cert "" "") "B·C adds 1 times its size to the estimate of A"
#guard mentions (cert "{\"term\":[\"B\",\"C\"],\"times\":-1}" "") "the certificate says -1"
#guard mentions (cert bc ",\"clear\":[{\"effects\":1,\"of\":2}]") "C is not clear of A·B"
#guard mentions (cert bc ",\"resolution\":4") "from 1 to the number of factors, 3"
#guard mentions (cert bc ",\"resolution\":2") "higher than 2"
#guard mentions (cert bc "" "\"variance\":0.5") "1/4 times the variance"
#guard mentions (cert bc "" "\"estimable\":false") "can be estimated"
#guard mentions (cert (bc ++ "," ++ bc) "") "twice"
#guard mentions (cert "{\"term\":[\"D\"],\"times\":1}" "") "unknown factor"
#guard mentions (cert "{\"term\":[\"A\",\"C\"],\"times\":1}" "") "not in the list"
/-- An effect equal to another in every test. -/
def twin (what : String) : String :=
  "{\"kind\":\"design-of-experiments\",\"factors\":[\"A\",\"B\"],\"tests\":[[-1,1],[1,-1]]," ++
  "\"model\":[{\"effect\":[],\"variance\":0.5},{\"effect\":[\"A\"]," ++ what ++
  "},{\"effect\":[\"B\"],\"estimable\":false}]}"
#guard passes (twin "\"estimable\":false")
#guard mentions (twin "\"variance\":0.5") "in every test, A = −B"
#guard passes ((twin "\"estimable\":false").replace "}]}" "}],\"resolution\":2}")
#guard mentions "{\"kind\":\"design-of-experiments\",\"factors\":[\"A\",\"B\",\"C\"],\"tests\":[\
    [1,1,1],[1,1,-1],[-1,-1,1],[-1,-1,-1]],\"model\":[{\"effect\":[],\"variance\":0.25}],\
    \"resolution\":3}" "at most 2, not 3: the product A·B sums to 4"
#guard mentions (twin "\"estimable\":false,\"variance\":0.5") "no variance"

/-! ### The theorems -/

/-- With resolution IV the main effect A is orthogonal to every product of two factors. -/
example (h : f4.check = true) (hR : f4.resolution = some (4, [0, 1, 2, 3])) :
    ∑ i, f4.word {0} i * f4.word {1, 2} i = 0 :=
  Problem.sum_mul_word h hR (by decide) (by decide) (by decide) (by decide)

end Englib.Tests.Experiment
