/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Enzyme
public import Englib.IndustrialBiotech.EnzymeKinetics

/-!
# Enzyme rate certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEnzyme.rate_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The reaction runs at least at the rate claimed**, at this substrate concentration and every
higher one. -/
theorem VerifiedEnzyme.rate_ge (V : VerifiedEnzyme) {T : ℚ} (h : V.S ≤ T) :
    V.v ≤ Enzyme.rate ⟨V.Vm, V.Km⟩ T :=
  V.ok.2.2.2.trans (saturation_le_saturation V.ok.1 V.ok.2.1 V.ok.2.2.1 h)

end Englib.Cert
