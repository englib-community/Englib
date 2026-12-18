/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.CalibrationChain
public import Englib.Practice.CalibrationChain

/-!
# Calibration-chain certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCalibrationChain.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **At each step with a limit, the expanded uncertainty is within it.** -/
theorem VerifiedCalibrationChain.within (V : VerifiedCalibrationChain) {k : ℕ} (hk : k < V.n)
    {L : ℚ} (hL : V.limit k = some L) :
    (V.c : ℝ) * Real.sqrt (CalibrationChain.upTo V.s k) ≤ L :=
  CalibrationChain.step_within (V.ok.elim fun _ h => CalibrationChain.check_of_checkB h) hk hL

end Englib.Cert
