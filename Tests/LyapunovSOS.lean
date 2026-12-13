/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Polynomial Lyapunov functions (sums of squares)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Polynomial Lyapunov functions (sums of squares) -/

/-- `ẋ = −x − x³`. -/
def cubicField : Fin 1 → MvPoly := ![[(-1, [1]), (-1, [3])]]

/-- `V = x²`, `ε = 1`, `α = 1`: `V − x² = 0` (Gram form with `D₁ = 0`), and
`−V̇ − 2V = 2x² + 2x⁴ − 2x² = 2x⁴`, the Gram form of `z₂ = [x²]` with `Q₂ = 2`. -/
def cubicSOS : SOSLyapunovCert 1 1 1 where
  V := [(1, [2])]
  eps := 1
  alpha := 1
  z₁ := ![[1]]
  L₁ := 1
  D₁ := ![0]
  z₂ := ![[2]]
  L₂ := 1
  D₂ := ![2]

/-- Kernel-checked validity. -/
theorem cubicSOS_valid : cubicSOS.Valid cubicField := by decide +kernel

/-- Hence every motion goes to zero. -/
example {x : ℝ → Fin 1 → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => MvPoly.ev (cubicField j) (MvPoly.env (x t))) t) :
    Filter.Tendsto (fun t => x t 0) Filter.atTop (nhds 0) :=
  cubicSOS_valid.tendsto_zero (by decide) hx 0

/-- A faster claimed decay, `α = 2`, is refused. -/
example : ¬ ({ cubicSOS with alpha := 2 } : SOSLyapunovCert 1 1 1).Valid cubicField := by
  decide +kernel

/-- `ẋ = −x + x³`: stable only for `|x| < 1`. -/
def unstableCubic : Fin 1 → MvPoly := ![[(-1, [1]), (1, [3])]]

/-- Region of attraction `x² < 1/4`: `V = x²`, multiplier `s = 2x²`, `α = 1/2`:
`−V̇ − V − 2x²(1/4 − x²) = 2x² − 2x⁴ − x² − x²/2 + 2x⁴ = x²/2`. -/
def roaCert : SOSRegionCert 1 1 1 1 where
  V := [(1, [2])]
  eps := 1
  alpha := 1 / 2
  level := 1 / 4
  z₁ := ![[1]]
  L₁ := 1
  D₁ := ![0]
  z₂ := ![[1]]
  L₂ := 1
  D₂ := ![1 / 2]
  z₃ := ![[1]]
  L₃ := 1
  D₃ := ![2]

/-- Kernel-checked validity. -/
theorem roaCert_valid : roaCert.Valid unstableCubic := by decide +kernel

/-- The same witness does not cover the level `1` (the edge of the true region). -/
example : ¬ ({ roaCert with level := 1 } : SOSRegionCert 1 1 1 1).Valid unstableCubic := by
  decide +kernel

/-- `x[k+1] = x[k]²`: `V = x²`, `ρ = 1/4`, region `x² ≤ 1/4`, multiplier `s = x²`. -/
def squareMap : Fin 1 → MvPoly := ![[(1, [2])]]

/-- The discrete certificate. -/
def squareCert : DTSOSCert 1 1 1 1 where
  V := [(1, [2])]
  eps := 1
  rho := 1 / 4
  level := 1 / 4
  z₁ := ![[1]]
  L₁ := 1
  D₁ := ![0]
  z₂ := ![[1]]
  L₂ := 1
  D₂ := ![0]
  z₃ := ![[1]]
  L₃ := 1
  D₃ := ![1]

/-- Kernel-checked validity. -/
theorem squareCert_valid : squareCert.Valid squareMap := by decide +kernel

/-- Hence every motion that starts with `x[0]² ≤ 1/4` goes to `0`. -/
example {x : ℕ → Fin 1 → ℝ} (hx : ∀ k, x (k + 1) = MvPoly.stepMap squareMap (x k))
    (h0 : MvPoly.ev squareCert.V (MvPoly.env (x 0)) ≤ squareCert.level) :
    Filter.Tendsto (fun k => x k 0) Filter.atTop (nhds 0) :=
  squareCert_valid.tendsto_zero (by decide +kernel) hx (Or.inl h0) 0

/-- A larger level is refused. -/
example : ¬ ({ squareCert with level := 1 } : DTSOSCert 1 1 1 1).Valid squareMap := by
  decide +kernel

/-- Jitter of 1 or 2 samples on the integrator: mode `0` applies the newest command (slot `0`),
mode `1` the older one (slot `1`); the new command always enters slot `0`. -/
def intJitter : Fin 2 → Matrix (Fin 1 ⊕ Fin 2 × Fin 1) (Fin 1 ⊕ Fin 2 × Fin 1) ℚ :=
  StateSpace.jitterLoop !![(1 : ℚ)] !![1] !![-1/4] 2

example : intJitter 0 (.inl 0) (.inr (0, 0)) = 1 := by decide
example : intJitter 1 (.inl 0) (.inr (0, 0)) = 0 := by decide
example : intJitter 1 (.inl 0) (.inr (1, 0)) = 1 := by decide
example : intJitter 0 (.inr (1, 0)) (.inr (0, 0)) = 1 := by decide

end Englib.Tests
