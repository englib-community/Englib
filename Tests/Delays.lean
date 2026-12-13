/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Delays of several samples

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Delays of several samples -/

/-- An integrator `x[k+1] = x[k] + u[k]` with `u = −x/4` arriving two samples late: the loop
matrix takes the command from slot `0`, moves slot `1` to slot `0` and puts the new command
in slot `1`. -/
def intDelay2 : Matrix (Fin 1 ⊕ Fin 2 × Fin 1) (Fin 1 ⊕ Fin 2 × Fin 1) ℚ :=
  StateSpace.inputDelayLoop !![(1 : ℚ)] !![1] !![-1/4] 2

example : intDelay2 (.inl 0) (.inr (0, 0)) = 1 := by decide
example : intDelay2 (.inl 0) (.inr (1, 0)) = 0 := by decide
example : intDelay2 (.inr (0, 0)) (.inr (1, 0)) = 1 := by decide
example : intDelay2 (.inr (1, 0)) (.inl 0) = -1/4 := by decide +kernel

open Matrix in
/-- Any certificate for that matrix bounds the delayed integrator. -/
example {c : StateSpace.LyapunovCert (Fin 1 ⊕ Fin 2 × Fin 1) ℚ} (h : c.Valid intDelay2)
    {x : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 2 + 1) = !![(1 : ℚ)] *ᵥ x (k + 2) + !![(1 : ℚ)] *ᵥ (!![-1/4] *ᵥ x k))
    (k : ℕ) :
    x (k + 2) 0 ^ 2 ≤
      c.rho ^ k * quadForm c.P (StateSpace.delayState !![(-1/4 : ℚ)] 2 x 0) / c.eps :=
  h.inputDelay_sq_le hx k 0

end Englib.Tests
