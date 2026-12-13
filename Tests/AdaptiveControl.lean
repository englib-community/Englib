/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Adaptive control

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Adaptive control -/

/-- The adaptive bound applies to any error and estimates that satisfy the two equations. -/
example {e : ℝ → ℝ} {θ φ : ℝ → Fin 2 → ℝ} {θs : Fin 2 → ℝ}
    (he : ∀ t, HasDerivAt e (-3 * e t + 2 * ∑ i, (θ t i - θs i) * φ t i) t)
    (hθ : ∀ i t, HasDerivAt (fun s => θ s i) (-5 * e t * φ t i) t) {t : ℝ} (ht : 0 ≤ t) :
    |e t| ≤ Real.sqrt (Adaptive.lyapunov e θ θs 2 5 0) :=
  Adaptive.abs_error_le (by norm_num) (by norm_num) (by norm_num) he hθ ht

end Englib.Tests
