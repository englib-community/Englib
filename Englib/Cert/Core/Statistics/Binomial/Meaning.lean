/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.Binomial
public import Englib.Core.Statistics.Binomial

/-!
# Failure probability bound certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFailureProbabilityBound.rejects`.
-/

@[expose] public section

open ProbabilityTheory MeasureTheory
open scoped unitInterval

namespace Englib.Cert.VerifiedFailureProbabilityBound

variable (V : VerifiedFailureProbabilityBound)

/-- **The tests reject every failure probability from `pᵤ` on**: for every failure probability
`p ≥ pᵤ`, at most `k` failures in `n` independent trials (Mathlib's binomial distribution
`Bin(n, p)`) has probability at most `α`. -/
theorem rejects (p : I) (hp : (V.data.bound : ℝ) ≤ p) :
    Bin(V.data.trials, p).real (Set.Iic V.data.failures) ≤ (V.data.risk : ℝ) :=
  Statistics.binomial_Iic_le_of_le V.bound_mem.1 (by exact_mod_cast V.tail) p hp

end Englib.Cert.VerifiedFailureProbabilityBound
