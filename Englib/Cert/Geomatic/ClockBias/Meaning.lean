/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.ClockBias
public import Englib.Core.Constants
public import Englib.Core.Elementary.RatAbs
public import Englib.Geomatic.Satellite

/-!
# Receiver clock bias certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedClockBias.bias_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every clock error that explains the reading is at most the claim.** -/
theorem VerifiedClockBias.bias_le (V : VerifiedClockBias) {b : ℚ}
    (h : Satellite.IsPseudorange Constants.speedOfLight b V.d V.rho) : |b| ≤ V.bmax := by
  rw [h.bias Constants.pos.1.ne']
  simpa only [ClockBiasCheck, Rat.abs_eq_abs] using V.ok

end Englib.Cert
