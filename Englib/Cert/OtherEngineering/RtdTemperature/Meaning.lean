/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.RtdTemperature
public import Englib.OtherEngineering.Rtd

/-!
# Resistance thermometer certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRtdTemperature.reads`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The sensor is at least at the temperature claimed**, and so at any higher reading. -/
theorem VerifiedRtdTemperature.reads (V : VerifiedRtdTemperature) {R' : ℚ} (h : V.R ≤ R') :
    V.T ≤ Rtd.temperature V.R0 V.alpha R' := by
  obtain ⟨hR, ha, hT⟩ := V.ok
  exact hT.trans (Rtd.temperature_mono hR ha h)

end Englib.Cert
