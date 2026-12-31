/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# The check of a large sparse symmetric model (definitions only)

This file holds only the computations of the `sparse-system` check, with no import, so that a
native program can run them quickly (`englib-check`). What they prove is in
`Englib.Core.Linear.SparseSolve`.

The model is `K u = f`, with `K` given by rows of whole numbers over one denominator `dK`. The
certificate gives sparse columns `ℓₖ` of whole numbers and three whole numbers `cK > 0`,
`m > 0`, `cL ≥ 0`. The check forms the leftover

  `E = cK K_num − m I − cL Σₖ ℓₖ ℓₖᵀ`

as a list of entries, adds up equal positions (after sorting), and checks that it is diagonally
dominant. Then `xᵀ K x ≥ μ |x|²` with `μ = m / (cK dK)`.

## Main definitions

* `SparseSolve.psdOk`, `SparseSolve.eTerms`, `SparseSolve.solveOk`.

## Tags

sparse matrix, Cholesky, positive definite, error bound

## Summary

- Listed as: `Core.Linear.SparseCheck`, `Core.Linear.SparseSolve`
- Contents: error bounds for large sparse symmetric models, from a rounded Cholesky factor
- Results: **`K` is at least `μ` stiff; every entry of `u − v` is at most `|r| / μ`**; the solution
  exists
-/

@[expose] public section

namespace Englib

namespace SparseSolve

/-- A sparse row or vector of whole numbers: pairs (column, value). A column may appear more
than once; the values then add up. -/
abbrev Row := List (Nat × Int)

/-- An entry `((i, j), a)` of a quadratic form with whole coefficients: `a xᵢ xⱼ`. -/
abbrev Entry := (Nat × Nat) × Int

/-- One step of `mergeRuns`: add the pair to the head of the list if they share the key. -/
def mergeStep {α : Type} [DecidableEq α] (acc : List (α × Int)) (t : α × Int) :
    List (α × Int) :=
  match acc with
  | s :: rest => if s.1 = t.1 then (s.1, s.2 + t.2) :: rest else t :: acc
  | [] => [t]

/-- Add up the values of neighbouring pairs with the same key (the result is reversed). After
sorting, every key then appears once. -/
def mergeRuns {α : Type} [DecidableEq α] (l : List (α × Int)) : List (α × Int) :=
  l.foldl mergeStep []

/-- Write the position with the smaller index first (`a xᵢ xⱼ = a xⱼ xᵢ`). -/
def canon (t : Entry) : Entry := ((min t.1.1 t.1.2, max t.1.1 t.1.2), t.2)

/-- The order of positions: by row, then by column. -/
def entryLe (a b : Entry) : Bool := a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)

/-- A lower bound of twice the entry by squares: `2 a xᵢ²` on the diagonal, else
`−|a| xᵢ² − |a| xⱼ²`. -/
def lower (t : Entry) : List (Nat × Int) :=
  if t.1.1 = t.1.2 then [(t.1.1, 2 * t.2)]
  else [(t.1.1, -(t.2.natAbs : Int)), (t.1.2, -(t.2.natAbs : Int))]

/-- **The positivity check**: add up equal positions; bound each entry below by squares; add up
the squares of each index; every total must be at least 0 (diagonal dominance). -/
def psdOk (T : List Entry) : Bool :=
  let N := mergeRuns ((T.map canon).mergeSort entryLe)
  let D := mergeRuns ((N.flatMap lower).mergeSort fun a b => decide (a.1 ≤ b.1))
  D.all fun t => decide (0 ≤ t.2)

/-- The first unknown where `psdOk` fails (its row total is below 0), for messages only. -/
def psdFirstBad (T : List Entry) : Option Nat :=
  let N := mergeRuns ((T.map canon).mergeSort entryLe)
  let D := mergeRuns ((N.flatMap lower).mergeSort fun a b => decide (a.1 ≤ b.1))
  (D.find? fun t => decide (t.2 < 0)).map (·.1)

/-- The entries of `c K`, for `K` given by its rows. -/
def kTerms (K : Array Row) (c : Int) : List Entry :=
  (List.range K.size).flatMap fun i => (K.getD i []).map fun p => ((i, p.1), c * p.2)

/-- The entries of `−c ℓ ℓᵀ`, each pair of places once: `−c a²` on the diagonal and
`−2 c a b` for two places of the list. -/
def outerHalf (c : Int) : Row → List Entry
  | [] => []
  | p :: l =>
    ((p.1, p.1), -(c * (p.2 * p.2))) :: ((l.map fun q => ((p.1, q.1), -(2 * c * (p.2 * q.2)))) ++
      outerHalf c l)

/-- **The leftover** `cK K − m I − cL Σₖ ℓₖ ℓₖᵀ`, as a list of entries. -/
def eTerms (K : Array Row) (cK m cL : Int) (L : List Row) : List Entry :=
  kTerms K cK ++ (List.range K.size).map (fun i => ((i, i), -m)) ++ L.flatMap (outerHalf cL)

/-- A row of whole numbers times a vector of rationals. -/
def dotQ (x : Nat → Rat) (l : Row) : Rat := (l.map fun p => (p.2 : Rat) * x p.1).sum

/-- The residual `fᵢ − (K v)ᵢ` of the model `(K_num / dK) u = f`. -/
def resid (K : Array Row) (dK : Nat) (f v : Nat → Rat) (i : Nat) : Rat :=
  f i - dotQ v (K.getD i []) / dK

/-- The absolute value of a rational. -/
def absQ (q : Rat) : Rat := if q < 0 then -q else q

/-- The stiffness `μ = m / (cK dK)` proved by the check. -/
def stiffness (dK : Nat) (cK m : Int) : Rat := (m : Rat) / ((cK : Rat) * (dK : Rat))

/-- The sum of the squares of the residual. -/
def resid2 (K : Array Row) (dK : Nat) (f v : Nat → Rat) : Rat :=
  ((List.range K.size).map fun i => resid K dK f v i * resid K dK f v i).foldl (· + ·) 0

/-- **The check**: the numbers have the right signs; every column is in range; the leftover
passes `psdOk`; and for every entry, `limᵢ ≥ |vᵢ|` and `μ² (limᵢ − |vᵢ|)² ≥ |r|²`. -/
def solveOk (K : Array Row) (dK : Nat) (cK m cL : Int) (L : List Row) (f v lim : Nat → Rat) :
    Bool :=
  let n := K.size
  let μ := stiffness dK cK m
  let r2 := resid2 K dK f v
  decide (0 < dK) && decide (0 < cK) && decide (0 < m) && decide (0 ≤ cL) &&
  (List.range n).all (fun i => (K.getD i []).all fun p => decide (p.1 < n)) &&
  psdOk (eTerms K cK m cL L) &&
  (List.range n).all fun i =>
    decide (absQ (v i) ≤ lim i) &&
      decide (r2 ≤ μ * μ * ((lim i - absQ (v i)) * (lim i - absQ (v i))))

end SparseSolve

end Englib
