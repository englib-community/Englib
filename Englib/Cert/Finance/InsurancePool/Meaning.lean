/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.InsurancePool
public import Englib.Finance.Insurance

/-!
# Insurance pool certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedInsurancePool.variance_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The variance of the average loss is at most the claim**, with this pool and any larger one. -/
theorem VerifiedInsurancePool.variance_le (V : VerifiedInsurancePool) {m : ℕ} (h : V.n ≤ m) :
    Insurance.pooledVariance V.v m ≤ V.vmax :=
  (Insurance.pooledVariance_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

end Englib.Cert
