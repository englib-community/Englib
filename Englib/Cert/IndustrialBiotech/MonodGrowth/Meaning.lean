/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.MonodGrowth
public import Englib.IndustrialBiotech.Monod
public import Englib.Core.Saturation

/-!
# Monod growth certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMonodGrowth.rate_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The microbes grow at least at the rate claimed**, at this concentration and every higher
one; the claim is at most `μ_max`. -/
theorem VerifiedMonodGrowth.rate_ge (V : VerifiedMonodGrowth) {T : ℚ} (h : V.S ≤ T) :
    V.r ≤ Monod.rate V.mu V.Ks T ∧ V.r ≤ V.mu :=
  ⟨V.ok.2.2.2.trans (saturation_le_saturation V.ok.1 V.ok.2.1 V.ok.2.2.1 h),
    V.ok.2.2.2.trans (Monod.rate_le V.ok.1 V.ok.2.1 V.ok.2.2.1)⟩

end Englib.Cert
