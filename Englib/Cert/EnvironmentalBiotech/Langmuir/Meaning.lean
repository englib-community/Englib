/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Langmuir
public import Englib.EnvironmentalBiotech.Langmuir

/-!
# Biosorption uptake certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLangmuirUptake.holds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The sorbent holds at least the uptake claimed** at this concentration and any higher, and the
claim is at most the capacity. -/
theorem VerifiedLangmuirUptake.holds (V : VerifiedLangmuirUptake) {c : ℚ} (h : V.C ≤ c) :
    V.q ≤ Langmuir.uptake V.qm V.b c ∧ V.q ≤ V.qm := by
  obtain ⟨hq, hb, hC, hle⟩ := V.ok
  exact ⟨hle.trans (Langmuir.uptake_mono hq hb hC h),
    hle.trans (Langmuir.uptake_le hq (mul_nonneg hb hC))⟩

end Englib.Cert
