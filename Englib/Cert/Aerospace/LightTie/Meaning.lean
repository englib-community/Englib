/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.LightTie
public import Englib.Aerospace.LightTie

/-!
# Lightweight tie certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLightTie.light`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The tie weighs at most the mass claimed**, and so does one of any material with a higher
specific strength. -/
theorem VerifiedLightTie.light (V : VerifiedLightTie) {ρ σ : ℚ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : V.sigma / V.rho ≤ σ / ρ) : LightTie.mass ρ σ V.L V.F ≤ V.M := by
  obtain ⟨h1, h2, hLF, hM⟩ := V.ok
  exact (LightTie.mass_le hLF hρ hσ h1 h2 h).trans hM

end Englib.Cert
