/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.CrystalSize
public import Englib.Nanotechnology.Scherrer

/-!
# Crystallite size certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCrystalSize.size_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The crystallites are at most the size claimed**, and so are those giving any broader peak. -/
theorem VerifiedCrystalSize.size_le (V : VerifiedCrystalSize) {b : ℚ} (h : V.beta ≤ b) :
    Scherrer.size V.k V.w b V.ct ≤ V.Lmax :=
  (Scherrer.size_anti V.ok.1 V.ok.2.1 V.ok.2.2.1 h).trans V.ok.2.2.2

end Englib.Cert
