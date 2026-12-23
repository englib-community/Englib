/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Defs

/-!
# Rounding errors of common algorithms: definitions

The definitions of `Englib.Core.Float.Error` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib. Each computes a
bound on the rounding error of an algorithm in a format, or `none` when a condition of the
bound fails (an intermediate result may overflow, or the factor `1 / (1 − k u)` is undefined).
The bounds are rounded up (`upQ`) at each step, so that the numbers stay short; the theorems
show that each is at least the exact bound.
-/

@[expose] public section

namespace Englib

namespace Float

/-- `Σ |t|`, rounded up at each step. -/
def absSumUp (ts : List Rat) : Rat := ts.foldl (fun s t => upQ (s + qabs t)) 0

/-- `upQ (1 / (1 − k u))`, at least `(1 + u)^k` when `k u < 1`. -/
def powUp (F : Fmt) (k : Nat) : Rat := upQ (1 / (1 - k * F.u))

/-- A bound on the error of a sum of the terms `ts`, in any order and grouping: with `n` terms,
`A ≥ Σ |t|` and `P ≥ (1 + u)^(n−1)`, `(P − 1) A + (n − 1) P eta`. `none` without a term, or if
a partial sum may overflow. -/
def sumErrUp (F : Fmt) (ts : List Rat) : Option Rat :=
  let n := ts.length
  let A := absSumUp ts
  let P := powUp F (n - 1)
  if 0 < n ∧ 0 ≤ F.u ∧ 0 ≤ F.eta ∧ ((n - 1 : Nat) : Rat) * F.u < 1 ∧
      P * (A + ((n - 1 : Nat) : Rat) * F.eta) ≤ F.max then
    some ((P - 1) * A + ((n - 1 : Nat) : Rat) * P * F.eta)
  else none

/-- A bound on the error of the dot product of `a` and `b` (the same length `n`), each product
rounded (or exact, as in a fused multiply-add), summed in any order: with `A ≥ Σ |aᵢ bᵢ|` and
`P ≥ (1 + u)^(n−1)`, `(P − 1)((1 + u) A + n eta) + (n − 1) P eta + u A + n eta`. `none` if the
lengths differ, without a term, or if a product or a partial sum may overflow. -/
def dotErrUp (F : Fmt) (a b : List Rat) : Option Rat :=
  let ts := List.zipWith (· * ·) a b
  let n := ts.length
  let A := absSumUp ts
  let P := powUp F (n - 1)
  if a.length = b.length ∧ 0 < n ∧ 0 ≤ F.u ∧ 0 ≤ F.eta ∧ ((n - 1 : Nat) : Rat) * F.u < 1 ∧
      ts.all (fun t => decide (qabs t ≤ F.max)) = true ∧
      P * ((1 + F.u) * A + n * F.eta + ((n - 1 : Nat) : Rat) * F.eta) ≤ F.max then
    some ((P - 1) * ((1 + F.u) * A + n * F.eta) + ((n - 1 : Nat) : Rat) * P * F.eta +
      F.u * A + n * F.eta)
  else none

/-- Horner's rule on the coefficients `as` (from `a₀`) at `x`, step by step from the leading
coefficient: for each suffix, bounds `Q ≥ Σ |aᵢ| |x|ⁱ` and `e` on the part of the error due to
`eta`, if that step's intermediate results cannot overflow. -/
def hornerScan (F : Fmt) (x : Rat) : List Rat → Option (Rat × Rat)
  | [] => none
  | [a] => if qabs a ≤ F.max then some (qabs a, 0) else none
  | a :: b :: bs => (hornerScan F x (b :: bs)).bind fun p =>
      let j := bs.length + 1
      let Q := upQ (qabs a + qabs x * p.1)
      let e := upQ ((1 + F.u) ^ 2 * qabs x * p.2 + (2 + F.u) * F.eta)
      if ((2 * j : Nat) : Rat) * F.u < 1 ∧ powUp F (2 * j) * Q + e ≤ F.max then some (Q, e)
      else none

/-- A bound on the error of Horner's rule for the polynomial of coefficients `as` (from `a₀`)
at `x`, with or without fused multiply-add: `(P − 1) Q + e`, with `P ≥ (1 + u)^(2n)`, `n` the
degree. `none` if a condition fails. -/
def hornerErrUp (F : Fmt) (x : Rat) (as : List Rat) : Option Rat :=
  if 0 ≤ F.u ∧ 0 ≤ F.eta then
    (hornerScan F x as).map fun p => (powUp F (2 * (as.length - 1)) - 1) * p.1 + p.2
  else none

/-- One row of a triangular solve, `x = fl(fl(b − Σ lⱼ xⱼ) / d)`, given bounds `(Xⱼ, eⱼ)` on
the unknowns already computed (`|x̂ⱼ| ≤ Xⱼ`, `|x̂ⱼ − xⱼ| ≤ eⱼ`, newest first, aligned with
`row`): the bounds `(X, e)` of the new unknown, or `none` if a condition fails. With
`A ≥ |b| + Σ |lⱼ| Xⱼ`, `n` the number of products and `P ≥ (1 + u)^n`, the residual of the
row is at most `R = E + u (A + E) + eta |d|` (`E` the bound of the sum), so
`|x̂ − x| ≤ (R + Σ |lⱼ| eⱼ) / |d|`. -/
def triStep (F : Fmt) (row : List Rat) (d b : Rat) (ps : List (Rat × Rat)) :
    Option (Rat × Rat) :=
  let Xs := ps.map Prod.fst
  let es := ps.map Prod.snd
  let n := row.length
  let A := upQ (qabs b + absSumUp (List.zipWith (· * ·) row Xs))
  let P := powUp F n
  let E := (P - 1) * ((1 + F.u) * A + ((n + 1 : Nat) : Rat) * F.eta) +
    (n : Rat) * P * F.eta + F.u * A + ((n + 1 : Nat) : Rat) * F.eta
  let R := E + F.u * (A + E) + F.eta * qabs d
  if row.length = ps.length ∧ d ≠ 0 ∧ (n : Rat) * F.u < 1 ∧ qabs b ≤ F.max ∧
      (List.zipWith (· * ·) row Xs).all (fun t => decide (qabs t ≤ F.max)) = true ∧
      P * ((1 + F.u) * A + ((n + 1 : Nat) : Rat) * F.eta + (n : Rat) * F.eta) ≤ F.max ∧
      (A + E) / qabs d ≤ F.max then
    some (upQ ((1 + F.u) * (A + E) / qabs d + F.eta),
      upQ ((R + absSumUp (List.zipWith (· * ·) row es)) / qabs d))
  else none

/-- A triangular solve, row by row, the last row solved first in the list (each row: the
coefficients of the unknowns already computed, newest first, the diagonal and the right-hand
side): the bounds `(X, e)` of every unknown, newest first, or `none`. -/
def triScan (F : Fmt) : List (List Rat × Rat × Rat) → Option (List (Rat × Rat))
  | [] => some []
  | (row, d, b) :: rows => (triScan F rows).bind fun ps => (triStep F row d b ps).map (· :: ps)

/-- A bound on the error of every unknown of a triangular solve (`triScan`), the largest `e`. -/
def triErrUp (F : Fmt) (rows : List (List Rat × Rat × Rat)) : Option Rat :=
  if 0 ≤ F.u ∧ 0 ≤ F.eta then
    (triScan F rows).map fun ps => ps.foldl (fun m p => max m p.2) 0
  else none

/-- The rows of forward substitution for the lower triangular matrix `L` (rows top to bottom)
and the right-hand side `b`, in the form of `triScan`: the last row first, each row's
coefficients newest first. -/
def lowerRows (L : List (List Rat)) (b : List Rat) : List (List Rat × Rat × Rat) :=
  ((List.zip L b).zipIdx.map fun ((r, bi), i) => ((r.take i).reverse, r.getD i 0, bi)).reverse

/-- The rows of back substitution for the upper triangular matrix `U` (rows top to bottom) and
the right-hand side `b`, in the form of `triScan`: the first row last solved, so first in the
list, each row's coefficients newest first (from the diagonal outwards). -/
def upperRows (U : List (List Rat)) (b : List Rat) : List (List Rat × Rat × Rat) :=
  (List.zip U b).zipIdx.map fun ((r, bi), i) => (r.drop (i + 1), r.getD i 0, bi)

end Float

end Englib
