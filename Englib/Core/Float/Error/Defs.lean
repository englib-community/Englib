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

end Float

end Englib
