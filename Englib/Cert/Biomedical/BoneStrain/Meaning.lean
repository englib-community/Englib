/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.BoneStrain
public import Englib.Biomedical.Mechanostat

/-!
# Bone strain zone certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBoneStrain.zone_eq`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The strain is in the band**: zone 1. -/
theorem VerifiedBoneStrain.zone_eq (V : VerifiedBoneStrain) :
    Mechanostat.zone V.lo V.hi (Mechanostat.strain V.s V.E) = 1 := by
  have h_V_ok := V.ok
  simp only [BoneStrainCheck, Englib.Mechanostat.strainQ_eq] at h_V_ok
  obtain ⟨_, h1, h2⟩ := h_V_ok
  unfold Mechanostat.zone
  split_ifs with a
  · exact absurd a (not_lt.2 h1)
  · rfl

end Englib.Cert
