/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Decay of free vibrations

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Decay of free vibrations -/

/-- `ẍ + 3 ẋ + 2 x = 0` (poles `−1`, `−2`). -/
def dampedOsc : LinearVibration (Fin 1) ℚ := ⟨1, 3, 2⟩

/-- Its decay certificate (`α = 817/2000`), from `vibration_decay_certificate`. -/
def dampedCert : StateSpace.CTLyapunovCert (Fin 1 ⊕ Fin 1) ℚ where
  P := Matrix.fromBlocks !![13/6] !![1/2] !![1/2] !![1/3]
  eps := 17/180
  alpha := 817/2000
  L₁ := Matrix.fromBlocks 1 0 !![90/373] 1
  D₁ := Sum.elim ![373/180] ![7939/67140]
  L₂ := Matrix.fromBlocks 1 0 !![-2451/1379] 1
  D₂ := Sum.elim ![1379/6000] ![13313/8274000]

theorem dampedCert_valid : dampedCert.Valid (LinearVibration.firstOrder 1 dampedOsc) := by
  decide +kernel

/-- Hence every free vibration of the oscillator decays like `e^{−0.4085 t}`. -/
example {x v : ℝ → Fin 1 → ℝ}
    (h : (⟨dampedOsc.M.map (Rat.cast : ℚ → ℝ), dampedOsc.C.map Rat.cast,
      dampedOsc.K.map Rat.cast⟩ : LinearVibration (Fin 1) ℝ).IsSolution x v) {t : ℝ}
    (ht : 0 ≤ t) :
    x t 0 ^ 2 ≤ Real.exp (-(2 * (dampedCert.alpha : ℝ)) * t) *
      quadForm (dampedCert.P.map Rat.cast) (LinearVibration.state x v 0) /
        (dampedCert.eps : ℝ) := by
  have hc := dampedCert_valid.map_rat
  rw [LinearVibration.firstOrder_map] at hc
  have hM : (1 : Matrix (Fin 1) (Fin 1) ℚ).map (Rat.cast : ℚ → ℝ) * dampedOsc.M.map Rat.cast =
      1 := by
    ext i j; fin_cases i; fin_cases j; simp [dampedOsc]
  exact LinearVibration.decay_sq_le hM hc h ht 0

end Englib.Tests
