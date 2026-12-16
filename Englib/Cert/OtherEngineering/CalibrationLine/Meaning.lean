/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.CalibrationLine
public import Englib.OtherEngineering.Calibration

/-!
# Two-point calibration certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCalibrationLine.value_mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every reading of the span gives a value in the range.** -/
theorem VerifiedCalibrationLine.value_mem (V : VerifiedCalibrationLine) {r : ℚ} (h1 : V.ra ≤ r)
    (h2 : r ≤ V.rb) :
    V.lo ≤ Calibration.value V.r1 V.y1 V.r2 V.y2 r ∧
      Calibration.value V.r1 V.y1 V.r2 V.y2 r ≤ V.hi := by
  obtain ⟨hr, hy, -, hlo, hhi⟩ := V.ok
  exact ⟨hlo.trans (Calibration.mono hr hy h1), (Calibration.mono hr hy h2).trans hhi⟩

end Englib.Cert
