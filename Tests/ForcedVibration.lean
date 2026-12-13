/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Forced vibration: steady-state response

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Forced vibration: steady-state response -/

/-- One degree of freedom: `ẍ + ẋ + 2 x = cos t`. -/
def oneDof : LinearVibration (Fin 1) ℚ := ⟨1, 1, 2⟩

/-- Steady state `x(t) = ½ cos t + ½ sin t`, amplitude `√2/2 ≤ 3/4`. -/
def oneDofCert : LinearVibration.HarmonicCert (Fin 1) ℚ := ⟨![1], 1, ![1/2], ![1/2], ![3/4]⟩

theorem oneDofCert_valid : oneDofCert.Valid oneDof := by decide +kernel

/-- Hence, at every real time, `|x(t)| ≤ 3/4`. -/
example (t : ℝ) :
    |LinearVibration.harmonic (fun i => ((oneDofCert.a i : ℚ) : ℝ))
      (fun i => ((oneDofCert.b i : ℚ) : ℝ)) (oneDofCert.Ω : ℝ) t 0| ≤ ((oneDofCert.A 0 : ℚ) : ℝ) :=
  oneDofCert_valid.map_rat.abs_le t 0

/-- An amplitude limit of `1/2` is too strict (`√2/2 > 1/2`). -/
example : ¬ (⟨![1], 1, ![1/2], ![1/2], ![1/2]⟩ :
    LinearVibration.HarmonicCert (Fin 1) ℚ).Valid oneDof := by decide +kernel

end Englib.Tests
