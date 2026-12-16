/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Harvest
public import Englib.IndustrialBiotech.Growth

/-!
# Sustainable harvest certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHarvest.covered`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **At half the capacity the growth covers the harvest**, and no population size grows faster. -/
theorem VerifiedHarvest.covered (V : VerifiedHarvest) (x : ℚ) :
    V.h ≤ Growth.rate V.r V.k (V.k / 2) ∧
      Growth.rate V.r V.k x ≤ Growth.rate V.r V.k (V.k / 2) := by
  obtain ⟨hr, hk, hh⟩ := V.ok
  have e : Growth.rate V.r V.k (V.k / 2) = V.r * V.k / 4 := by
    unfold Growth.rate
    field_simp
    ring
  exact ⟨e ▸ hh, Growth.rate_le hr hk x⟩

end Englib.Cert
