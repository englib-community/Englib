/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.TieMass
public import Englib.Automotive.Lightweight

/-!
# Stiff tie mass certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTieMass.mass_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The tie weighs at most the claim**, in this material and in any with a lower `ρ / E`. -/
theorem VerifiedTieMass.mass_le (V : VerifiedTieMass) {ρ' E' : ℚ} (h : ρ' / E' ≤ V.rho / V.E) :
    Lightweight.tieMass ρ' E' V.k V.L ≤ V.m := by
  obtain ⟨-, hk, hL, hm⟩ := V.ok
  exact ((Lightweight.tieMass_le_iff (by positivity)).2 h).trans hm

end Englib.Cert
