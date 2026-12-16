/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Detection
public import Englib.EnvironmentalBiotech.Detection

/-!
# Detection limit certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDetection.detected`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The concentration is detected**, and so is every higher one. -/
theorem VerifiedDetection.detected (V : VerifiedDetection) {y : ℚ} (h : V.x ≤ y) :
    V.b + V.kf * V.s ≤ Detection.signal V.b V.m y :=
  (Detection.detected_iff V.ok.1).2 (((Detection.detected_iff V.ok.1).1 V.ok.2).trans h)

end Englib.Cert
