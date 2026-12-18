/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.Traverse
public import Englib.Geomatic.Traverse
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Traverse certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTraverse.closes`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The check, in the model's words. -/
theorem VerifiedTraverse.ok' (V : VerifiedTraverse) :
    (∀ i, 0 < V.l i) ∧ ∑ j, V.l j ≠ 0 ∧ ∀ i, V.c i = Traverse.corrected V.d V.l i := by
  simpa only [Traverse.correctedQ_eq, Fin.sum_ofFn] using V.ok

/-- **The corrected legs sum to zero.** -/
theorem VerifiedTraverse.closes (V : VerifiedTraverse) : ∑ i, V.c i = 0 := by
  have h : V.c = Traverse.corrected V.d V.l := funext V.ok'.2.2
  rw [h]
  exact Traverse.closes V.ok'.2.1

end Englib.Cert
