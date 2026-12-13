/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Lyapunov certificates (discrete-time LTI)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Lyapunov certificates (discrete-time LTI) -/

open StateSpace in
/-- Closed loop of the sampled double integrator with `K = (1/4, 7/8)`. -/
def diA : Matrix (Fin 2) (Fin 2) ℚ := !![(7/8 : ℚ), (9/16 : ℚ); (-1/4 : ℚ), (1/8 : ℚ)]

open StateSpace in
/-- Its Lyapunov certificate (produced by `examples/python/lyapunov.py`). -/
def diCert : LyapunovCert (Fin 2) ℚ where
  P := !![(281/108 : ℚ), (85/72 : ℚ); (85/72 : ℚ), (97/48 : ℚ)]
  eps := (1/2 : ℚ)
  rho := (1781/1997 : ℚ)
  L₁ := !![(1 : ℚ), (0 : ℚ); (255/454 : ℚ), (1 : ℚ)]
  D₁ := ![(227/108 : ℚ), (4673/5448 : ℚ)]
  L₂ := !![(1 : ℚ), (0 : ℚ); (-51/287 : ℚ), (1 : ℚ)]
  D₂ := ![(1435/1997 : ℚ), (869717/1146278 : ℚ)]

/-- Kernel-checked validity. -/
theorem diCert_valid : diCert.Valid diA := by decide +kernel

/-- Hence every state of the closed loop converges to zero. -/
example (x : Fin 2 → ℚ) (i : Fin 2) :
    Filter.Tendsto (fun k => ((diA ^ k).mulVec x) i) Filter.atTop (nhds 0) :=
  diCert_valid.tendsto_zero x i

/-- `P⁻¹` for `diCert`: its diagonal gives one bound per state. -/
def diPinv : Matrix (Fin 2) (Fin 2) ℚ := !![(2619/5008 : ℚ), -765/2504; -765/2504, 843/1252]

/-- Kernel check that `diPinv` is the inverse of `P`. -/
theorem diPinv_spec : diCert.P * diPinv = 1 := by decide +kernel

/-- Per-state bound: the position obeys `x² ≤ 0.52 ρᵏ V(x₀)`, tighter than the common
`x² ≤ 2 ρᵏ V(x₀)` from `ε = 1/2`. -/
example (x : Fin 2 → ℚ) (k : ℕ) :
    ((diA ^ k).mulVec x) 0 ^ 2 ≤ 2619/5008 * (diCert.rho ^ k * quadForm diCert.P x) :=
  diCert_valid.sq_le_inv diPinv_spec x k 0

/-- A certificate for a stable system does not certify an unstable one. -/
example : ¬ diCert.Valid !![(11/10 : ℚ), 1/10; 0, 9/10] := by decide +kernel

end Englib.Tests
