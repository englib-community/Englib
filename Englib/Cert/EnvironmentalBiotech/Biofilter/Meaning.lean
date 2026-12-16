/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Biofilter
public import Englib.EnvironmentalBiotech.Biofilter

/-!
# Biofilter loading certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBiofilterLoad.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The residence time and the loading are within the claims**; the loading is the concentration
over the residence time. -/
theorem VerifiedBiofilterLoad.within (V : VerifiedBiofilterLoad) :
    V.tmin ≤ Biofilter.residence V.Vb V.Q ∧ V.C0 / Biofilter.residence V.Vb V.Q ≤ V.Lmax := by
  obtain ⟨hV, hQ, ht, hL⟩ := V.ok
  exact ⟨ht, Biofilter.loading_eq hQ.ne' hV.ne' ▸ hL⟩

end Englib.Cert
