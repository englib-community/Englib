/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.CoulombBlockade
public import Englib.Core.Constants
public import Englib.Nanotechnology.CoulombBlockade

/-!
# Coulomb blockade certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCoulombBlockade.blocks`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The charging energy is at least the multiple claimed**, for this island and any smaller. -/
theorem VerifiedCoulombBlockade.blocks (V : VerifiedCoulombBlockade) {C' : ℚ} (h0 : 0 < C')
    (h : C' ≤ V.C) :
    V.r * (Constants.boltzmann * V.T) ≤ CoulombBlockade.charging Constants.elementaryCharge C' :=
  V.ok.2.trans (CoulombBlockade.charging_anti h0 h)

end Englib.Cert
