/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.Recycling
public import Englib.Environmental.Recycling
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Recycling certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRecycling.reaches`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The check, in the model's words. -/
theorem VerifiedRecycling.ok' (V : VerifiedRecycling) :
    0 < ∑ i, V.g i ∧ V.t ≤ Recycling.rate (∑ i, V.r i) (∑ i, V.g i) := by
  simpa only [Recycling.rateQ_eq, Fin.sum_ofFn] using V.ok

/-- **The total recycled is at least `target × total generated`.** -/
theorem VerifiedRecycling.reaches (V : VerifiedRecycling) : V.t * ∑ i, V.g i ≤ ∑ i, V.r i := by
  have h := V.ok'.2
  unfold Recycling.rate at h
  exact (le_div_iff₀ V.ok'.1).1 h

end Englib.Cert
