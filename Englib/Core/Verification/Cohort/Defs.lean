/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Mesh studies over a cohort: definitions

The definitions of `Englib.Core.Verification.Cohort` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Verification

namespace Cohort

/-- The largest absolute value of a list, `0` for the empty list: the infinity norm of a sampled
signal. -/
def maxAbs (l : List Rat) : Rat := l.foldl (fun m x => max m x.abs) 0

/-- The differences `a_i − b_i`, sample by sample. -/
def diffs (a b : List Rat) : List Rat := List.zipWith (· - ·) a b

/-- The error of one case on a mesh against the reference: `‖v − r‖∞` (absolute), or
`‖v − r‖∞ / ‖r‖∞` (relative, the scaled infinity norm of Galappaththige et al. 2022). A scalar
quantity is a list of one sample. -/
def caseError (relative : Bool) (v r : List Rat) : Rat :=
  if relative then maxAbs (diffs v r) / maxAbs r else maxAbs (diffs v r)

/-- The decidable form of "the error of the case is at most `m`": as many samples as the
reference, and `‖v − r‖∞ ≤ m` (absolute) or `‖r‖∞ > 0` and `‖v − r‖∞ ≤ m ‖r‖∞` (relative). -/
def ErrLe (relative : Bool) (v r : List Rat) (m : Rat) : Prop :=
  v.length = r.length ∧
    if relative then 0 < maxAbs r ∧ maxAbs (diffs v r) ≤ m * maxAbs r
    else maxAbs (diffs v r) ≤ m

instance (relative : Bool) (v r : List Rat) (m : Rat) : Decidable (ErrLe relative v r m) := by
  unfold ErrLe; split <;> infer_instance

/-- The mean of a list, `0` for the empty list. -/
def mean (es : List Rat) : Rat := es.sum / es.length

/-- The sum of the squared deviations from the mean, `Σ (e − ē)²`. -/
def sumSqDev (es : List Rat) : Rat := (es.map fun e => (e - mean es) ^ 2).sum

/-- The decidable form of "the coefficient of variation `s / ē` is at most `c`", with the sample
standard deviation `s = √(Σ (e − ē)² / (n − 1))`: `0 ≤ c`, `n ≥ 2`, `ē > 0` and
`Σ (e − ē)² ≤ (n − 1) c² ē²` (the square root squared out). -/
def CovLe (es : List Rat) (c : Rat) : Prop :=
  0 ≤ c ∧ 2 ≤ es.length ∧ 0 < mean es ∧ sumSqDev es ≤ (es.length - 1 : Rat) * c ^ 2 * mean es ^ 2

instance (es : List Rat) (c : Rat) : Decidable (CovLe es c) := by
  unfold CovLe; infer_instance

end Cohort

end Verification

end Englib
