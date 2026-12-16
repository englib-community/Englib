/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.CurvatureCorrection
public import Englib.Geomatic.Curvature

/-!
# Levelling curvature correction certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCurvatureCorrection.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The correction is at most the value claimed**, for this sight and any shorter one. -/
theorem VerifiedCurvatureCorrection.within (V : VerifiedCurvatureCorrection) {d' : ℚ}
    (h0 : 0 ≤ d') (h : d' ≤ V.d) : Curvature.correction V.kr d' V.R ≤ V.c := by
  obtain ⟨hk, hR, _, hc⟩ := V.ok
  exact (Curvature.correction_mono hk hR h0 h).trans hc

end Englib.Cert
