/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.CaptureIntensity
public import Englib.Chemical.CarbonCapture

/-!
# Carbon capture intensity certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCaptureIntensity.intensity_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The plant emits at most the claim per useful MWh**, with this captured share and any larger
one. -/
theorem VerifiedCaptureIntensity.intensity_le (V : VerifiedCaptureIntensity) {c' : ℚ}
    (h : V.cap ≤ c') : CarbonCapture.intensity V.e c' V.p ≤ V.Imax :=
  (CarbonCapture.intensity_anti V.ok.1 V.ok.2.2.2.2.1 h).trans V.ok.2.2.2.2.2

end Englib.Cert
