/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Covering arrays: definitions

The definitions of `Englib.Core.Experiment.Covering` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Covering

/-- A combination of levels of some factors: pairs (factor, level). -/
abbrev Combo := List (Nat × Nat)

/-- The test `x` (the level of each factor) has this combination. -/
def Combo.inTest (c : Combo) (x : Array Nat) : Bool := c.all fun p => x.getD p.1 0 == p.2

/-- The combination `c` is a part of `d`. -/
def Combo.within (c d : Combo) : Bool := c.all fun p => d.contains p

/-- **A permitted test**: a level of each factor, and none of the forbidden combinations. -/
def permitted (levels : Array Nat) (forbidden : List Combo) (x : Array Nat) : Bool :=
  decide (x.size = levels.size) &&
    ((List.range levels.size).all fun j => decide (x.getD j 0 < levels.getD j 0)) &&
    forbidden.all fun c => !c.inTest x

/-- Each combination of the list is impossible: whatever the level of the factor named with it, the
two together hold a combination that is forbidden or was shown impossible before. -/
def impossibleOk (levels : Array Nat) : List Combo → List (Combo × Nat) → Bool
  | _, [] => true
  | known, (c, f) :: r =>
    decide (f < levels.size) &&
      ((List.range (levels.getD f 0)).all fun a => known.any (·.within ((f, a) :: c))) &&
      impossibleOk levels (c :: known) r

/-- The combinations not covered, as they are found. -/
structure Tally where
  /-- How many are neither covered, nor impossible, nor listed. -/
  missing : Nat
  /-- How many are impossible. -/
  impossible : Nat
  /-- How many hold a combination that the plan lists as not covered. -/
  listed : Nat
  /-- The first ones of the missing. -/
  first : List Combo
  deriving Repr, Inhabited

/-- How many missing combinations are kept for the message. -/
def missingShown : Nat := 5

/-- One more combination that no test has: `cores` are impossible, `listed` is given up. -/
def Tally.note (cores listed : List Combo) (c : Combo) (s : Tally) : Tally :=
  if cores.any (·.within c) then { s with impossible := s.impossible + 1 }
  else if listed.any (·.within c) then { s with listed := s.listed + 1 }
  else { s with
    missing := s.missing + 1
    first := if s.missing < missingShown then s.first ++ [c] else s.first }

/-- The levels of the factor `j` in the tests, as the bits of a number. -/
def seen (j : Nat) (rows : List (Array Nat)) : Nat :=
  rows.foldl (fun m x => m ||| 2 ^ x.getD j 0) 0

/-- **Look for the combinations of `t` more factors that no test has.** `fs` are the factors left
(with their numbers of levels), `rows` the tests that have the combination `c` chosen so far. For
the last factor the levels seen are collected in one pass. -/
def scan (cores listed : List Combo) :
    Nat → List (Nat × Nat) → List (Array Nat) → Combo → Tally → Tally
  | 0, _, rows, c, s => if rows.isEmpty then s.note cores listed c else s
  | _ + 1, [], _, _, s => s
  | 1, (j, v) :: fs, rows, c, s =>
    let m := seen j rows
    scan cores listed 1 fs rows c <|
      if m = 2 ^ v - 1 then s else
        (List.range v).foldl (fun s a =>
          if m.testBit a then s else s.note cores listed ((j, a) :: c)) s
  | t + 2, (j, v) :: fs, rows, c, s =>
    scan cores listed (t + 2) fs rows c <|
      (List.range v).foldl (fun s a =>
        scan cores listed (t + 1) fs (rows.filter fun x => x.getD j 0 == a) ((j, a) :: c) s) s

/-- The list without repetitions. -/
def distinct {α : Type} [BEq α] : List α → List α
  | [] => []
  | a :: l => let r := distinct l; if r.contains a then r else a :: r

/-- The levels of the factors `S` in the test `x`. -/
def project (S : List Nat) (x : Array Nat) : List Nat := S.map fun j => x.getD j 0

/-- A plan, and what is said of it. -/
structure Problem where
  /-- The number of levels of each factor. -/
  levels : Array Nat
  /-- The level of each factor in each test. -/
  tests : List (Array Nat)
  /-- The strength: every combination of this many factors is wanted. -/
  strength : Nat
  /-- The combinations that no test may have. -/
  forbidden : List Combo
  /-- Combinations that no permitted test has, each with the factor that shows it. -/
  impossible : List (Combo × Nat)
  /-- Combinations that the plan says it does not cover. -/
  notCovered : List Combo
  /-- As many factors as the strength, and a number of tests that no plan can go below. -/
  atLeast : Option (List Nat × Nat)
  deriving Repr, Inhabited

/-- The combinations known to be impossible. -/
def Problem.cores (P : Problem) : List Combo := P.forbidden ++ P.impossible.map (·.1)

/-- The factors with their numbers of levels. -/
def Problem.factors (P : Problem) : List (Nat × Nat) :=
  (List.range P.levels.size).map fun j => (j, P.levels.getD j 0)

/-- What no test has. -/
def Problem.tally (P : Problem) : Tally :=
  scan P.cores P.notCovered P.strength P.factors P.tests [] ⟨0, 0, 0, []⟩

/-- The check of the lower bound: the tests have at least `n` different combinations of the factors
`S`. -/
def Problem.boundOk (P : Problem) (S : List Nat) (n : Nat) : Bool :=
  decide (S.length = P.strength) && decide S.Nodup && S.all (· < P.levels.size) &&
    decide (n ≤ (distinct (P.tests.map (project S))).length)

/-- The check without its longest part, `P.tally.missing = 0`. -/
def Problem.checkRest (P : Problem) : Bool :=
  (P.tests.all (permitted P.levels P.forbidden)) &&
    impossibleOk P.levels P.forbidden P.impossible &&
    P.atLeast.all fun b => P.boundOk b.1 b.2

/-! ### Its size -/

/-- The sums of the products of `0`, `1`, …, `t` of the numbers `l`: how many combinations of levels
there are, by the number of factors. -/
def comboCounts (t : Nat) (l : List Nat) : List Nat :=
  l.foldl (fun s v => s.zipWith (· + ·) (0 :: s.map (v * ·)))
    (1 :: List.replicate t 0)

end Covering

end Englib
