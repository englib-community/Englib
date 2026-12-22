/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Exp.Defs

/-!
# Poisson tails: definitions

The definitions of `Englib.Core.Statistics.Poisson` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Statistics

/-- The partial sum `Σ_{i ≤ k} mⁱ / i!` of the exponential series. -/
def expPartial (m : Rat) (k : Nat) : Rat :=
  (List.ofFn fun (i : Fin (k + 1)) => m ^ (i : Nat) / (Englib.fact i : Rat)).sum

/-- An upper bound on the probability of at most `k` events when `m` are expected (the Poisson
`P(N ≤ k) = e^{−m} Σ_{i ≤ k} mⁱ / i!`): the certified upper bound `ExpBounds.expHiQ (−m)` on
`e^{−m}` times the exact partial sum. -/
def poissonCdfHi (m : Rat) (k : Nat) : Rat := ExpBounds.expHiQ (-m) * expPartial m k

end Statistics

end Englib
