/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.ElasticStrain
public import Englib.Core.Elementary.RatAbs
public import Englib.Materials.Elasticity

/-!
# Elastic strain certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedElasticStrain.strains`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Each strain is at most the claim in size**, and the stored energy is not negative. -/
theorem VerifiedElasticStrain.strains (V : VerifiedElasticStrain) :
    |Elastic.strain V.E V.nu V.s1 V.s2 V.s3| ≤ V.em ∧
      |Elastic.strain V.E V.nu V.s2 V.s3 V.s1| ≤ V.em ∧
      |Elastic.strain V.E V.nu V.s3 V.s1 V.s2| ≤ V.em ∧
      0 ≤ Elastic.energy V.E V.nu V.s1 V.s2 V.s3 := by
  obtain ⟨hE, h1, h2, a, b, c⟩ := V.ok
  simp only [Elastic.strainQ_eq, Rat.abs_eq_abs] at a b c
  exact ⟨a, b, c, Elastic.energy_nonneg hE h1 h2 _ _ _⟩

end Englib.Cert
