/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.StrainGauge
public import Englib.OtherEngineering.StrainGauge

/-!
# Strain gauge certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStrainGauge.consistent`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The strain claimed gives exactly the change measured.** -/
theorem VerifiedStrainGauge.consistent (V : VerifiedStrainGauge) :
    StrainGauge.change V.F V.eps V.R = V.dR := by
  have h_V_ok := V.ok
  simp only [StrainGaugeCheck, Englib.StrainGauge.strainQ_eq] at h_V_ok
  obtain ⟨hF, hR, he⟩ := h_V_ok
  rw [← he]
  unfold StrainGauge.change StrainGauge.strain
  field_simp

end Englib.Cert
