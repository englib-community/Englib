/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Paired comparison of a simulation with measurements: definitions

The definitions of `Englib.Core.Validation.Paired` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Paired

/-- The sum of `f` over the pairs `(simulated, measured)`. -/
def sumOf (f : Rat × Rat → Rat) (xs : List (Rat × Rat)) : Rat :=
  xs.foldl (fun acc p => acc + f p) 0

/-- The sum of the squared differences `Σ (s − m)²`. -/
def sse (xs : List (Rat × Rat)) : Rat := sumOf (fun p => (p.1 - p.2) ^ 2) xs

/-- The sum of the differences `Σ (s − m)`. -/
def sumDiff (xs : List (Rat × Rat)) : Rat := sumOf (fun p => p.1 - p.2) xs

/-- The mean difference (bias) `Σ (s − m) / n`, simulated minus measured; `0` for no pairs. -/
def bias (xs : List (Rat × Rat)) : Rat := sumDiff xs / xs.length

/-- The decidable form of "the RMS error is at most `b`": `0 ≤ b` and `Σ (s − m)² ≤ n b²`. -/
def RmsLe (xs : List (Rat × Rat)) (b : Rat) : Prop :=
  0 ≤ b ∧ sse xs ≤ xs.length * b ^ 2

instance (xs : List (Rat × Rat)) (b : Rat) : Decidable (RmsLe xs b) := by
  unfold RmsLe; infer_instance

/-- `n Σ s m − Σ s Σ m`: `n²` times the sample covariance of the two series (divisor `n`). -/
def covN (xs : List (Rat × Rat)) : Rat :=
  xs.length * sumOf (fun p => p.1 * p.2) xs - sumOf (·.1) xs * sumOf (·.2) xs

/-- `n Σ s² − (Σ s)²`: `n²` times the sample variance of the simulated values (divisor `n`). -/
def varSimN (xs : List (Rat × Rat)) : Rat :=
  xs.length * sumOf (fun p => p.1 ^ 2) xs - sumOf (·.1) xs ^ 2

/-- `n Σ m² − (Σ m)²`: `n²` times the sample variance of the measured values (divisor `n`). -/
def varMeasN (xs : List (Rat × Rat)) : Rat :=
  xs.length * sumOf (fun p => p.2 ^ 2) xs - sumOf (·.2) xs ^ 2

/-- The decidable form of "Pearson's correlation is at least `r`", for `0 ≤ r`: both series
vary, the covariance is nonnegative, and `r² · var_s · var_m ≤ cov²` (the square root squared
out). -/
def CorrGe (xs : List (Rat × Rat)) (r : Rat) : Prop :=
  0 ≤ r ∧ 0 < varSimN xs ∧ 0 < varMeasN xs ∧ 0 ≤ covN xs ∧
    r ^ 2 * (varSimN xs * varMeasN xs) ≤ covN xs ^ 2

instance (xs : List (Rat × Rat)) (r : Rat) : Decidable (CorrGe xs r) := by
  unfold CorrGe; infer_instance

end Paired

end Englib
