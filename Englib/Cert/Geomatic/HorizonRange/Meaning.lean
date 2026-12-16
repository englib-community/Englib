/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.HorizonRange
public import Englib.Geomatic.Horizon

/-!
# Horizon distance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHorizonRange.visible`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The point is within the horizon**, from this height and any higher. -/
theorem VerifiedHorizonRange.visible (V : VerifiedHorizonRange) {h' : ℚ} (h : V.h ≤ h') :
    V.d ^ 2 ≤ Horizon.reachSq V.R h' :=
  V.ok.2.2.trans (Horizon.reachSq_mono V.ok.1 V.ok.2.1 h)

end Englib.Cert
