/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Premiums and pooling: definitions

The definitions of `Englib.Finance.Insurance` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350206`
-/

@[expose] public section

namespace Englib

namespace Insurance

/-- Premium: loading `θ`, probability `p`, loss `L`.
Over `Rat`, the model's `premium` (`premiumQ_eq`). -/
def premiumQ (θ p L : Rat) : Rat := (1 + θ) * (p * L)

/-- Variance of the average loss of `n` policies of variance `v`.
Over `Rat`, the model's `pooledVariance` (`pooledVarianceQ_eq`). -/
def pooledVarianceQ (v : Rat) (n : Nat) : Rat := v / n

end Insurance

end Englib
