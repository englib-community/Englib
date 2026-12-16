/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.DrugLoading
public import Englib.IndustrialBiotech.Nanocarrier

/-!
# Drug loading certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDrugLoading.content_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The drug content is at least the claim**, with this load and any larger one; the claim is
below 1. -/
theorem VerifiedDrugLoading.content_ge (V : VerifiedDrugLoading) {d' : ℚ} (h : V.d ≤ d') :
    V.f ≤ Nanocarrier.content d' V.cm ∧ V.f < 1 :=
  ⟨V.ok.2.2.trans (Nanocarrier.content_mono V.ok.1 V.ok.2.1 h),
    V.ok.2.2.trans_lt (Nanocarrier.content_lt_one V.ok.1 V.ok.2.1)⟩

end Englib.Cert
