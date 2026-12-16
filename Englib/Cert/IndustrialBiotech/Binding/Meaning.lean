/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Binding
public import Englib.IndustrialBiotech.Biosensor

/-!
# Binding fraction certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBinding.bound_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **At least the share claimed is bound**, at this concentration and every higher one; the claim
is below 1. -/
theorem VerifiedBinding.bound_ge (V : VerifiedBinding) {c' : ℚ} (h : V.c ≤ c') :
    V.f ≤ Biosensor.bound V.KD c' ∧ V.f < 1 :=
  ⟨V.ok.2.2.trans (Biosensor.bound_mono V.ok.1 V.ok.2.1 h),
    V.ok.2.2.trans_lt (Biosensor.bound_lt_one V.ok.1 V.ok.2.1)⟩

end Englib.Cert
