/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.ChemostatBiomass
public import Englib.EnvironmentalBiotech.Chemostat

/-!
# Chemostat biomass certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedChemostatBiomass.steady`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The culture has a steady state with at least the biomass claimed.** -/
theorem VerifiedChemostatBiomass.steady (V : VerifiedChemostatBiomass) :
    let c : Chemostat ℚ := ⟨V.mu, V.Ks, V.Y, V.D, V.Sin⟩
    c.dS c.sStar c.xStar = 0 ∧ c.dX c.sStar c.xStar = 0 ∧ V.X ≤ c.xStar := by
  obtain ⟨hK, hD, hDm, hY, hX⟩ := V.ok
  exact ⟨(Chemostat.star_steady (c := ⟨V.mu, V.Ks, V.Y, V.D, V.Sin⟩) hK hD hDm hY.ne').1,
    (Chemostat.star_steady (c := ⟨V.mu, V.Ks, V.Y, V.D, V.Sin⟩) hK hD hDm hY.ne').2, hX⟩

end Englib.Cert
