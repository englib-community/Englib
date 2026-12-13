/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Lyapunov certificates (continuous-time LTI)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Lyapunov certificates (continuous-time LTI) -/

open StateSpace in
/-- Mass-spring-damper `x'' + x'/2 + x = 0`, state `(x, x')`. -/
def msdA : Matrix (Fin 2) (Fin 2) ℚ := !![(0 : ℚ), 1; -1, -1/2]

open StateSpace in
/-- Its certificate (produced by `examples/python/lyapunov_continuous.py`). -/
def msdCert : CTLyapunovCert (Fin 2) ℚ where
  P := !![(9/4 : ℚ), 1/2; 1/2, 2]
  eps := 1/2
  alpha := 1/17
  L₁ := !![(1 : ℚ), 0; 2/7, 1]
  D₁ := ![7/4, 19/14]
  L₂ := !![(1 : ℚ), 0; -2/25, 1]
  D₂ := ![25/34, 19/25]

/-- Kernel-checked validity over `ℚ`. -/
theorem msdCert_valid : msdCert.Valid msdA := by decide +kernel

/-- Hence every real solution of `ẋ = A x` converges to zero. -/
example {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, HasDerivAt x ((msdA.map (Rat.cast : ℚ → ℝ)).mulVec (x t)) t) (i : Fin 2) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  msdCert_valid.map_rat.tendsto_zero hx i

/-- That motion exists from every starting state (it is `exp(t A) x₀`), so the
mass-spring-damper returns to rest from anywhere. -/
example (x₀ : Fin 2 → ℝ) (i : Fin 2) :
    Filter.Tendsto (fun t => ContLTI.freeResponse (msdA.map (Rat.cast : ℚ → ℝ)) x₀ t i)
      Filter.atTop (nhds 0) :=
  msdCert_valid.map_rat.freeResponse_tendsto_zero x₀ i

/-- With `A = 0` nothing moves: the free response stays at its starting state. -/
example (x₀ : Fin 2 → ℝ) (t : ℝ) : ContLTI.freeResponse 0 x₀ t = x₀ := by
  simp [ContLTI.freeResponse]

/-- Per-state bound for the mass-spring-damper: with `P⁻¹ = [[8, −2], [−2, 9]] / 17`, the
position obeys `x(t)² ≤ (8/17) e^{−2αt} V(x(0))`, tighter than `2 e^{−2αt} V(x(0))` from
`ε = 1/2`. -/
example {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, HasDerivAt x ((msdA.map (Rat.cast : ℚ → ℝ)).mulVec (x t)) t) {t : ℝ}
    (ht : 0 ≤ t) :
    x t 0 ^ 2 ≤ (8 / 17 : ℝ) * (Real.exp (-(2 * (msdCert.alpha : ℝ)) * t) *
      quadForm (msdCert.P.map (Rat.cast : ℚ → ℝ)) (x 0)) := by
  have hG : msdCert.P * !![(8/17 : ℚ), -2/17; -2/17, 9/17] = 1 := by decide +kernel
  have e := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) hG
  simp only [RingHom.map_mul, map_one] at e
  have h := msdCert_valid.map_rat.sq_le_inv e hx ht 0
  convert h using 2
  simp

/-- The certificate does not certify the undamped oscillator. -/
example : ¬ msdCert.Valid !![(0 : ℚ), 1; -1, 0] := by decide +kernel

/-- The JSON checker accepts the same certificate. -/
def msdJson : String :=
  "{\"kind\":\"ctlti-lyapunov\",\"A\":[[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]," ++
  "[{\"num\":-1,\"den\":1},{\"num\":-1,\"den\":2}]],\"P\":[[{\"num\":9,\"den\":4}," ++
  "{\"num\":1,\"den\":2}],[{\"num\":1,\"den\":2},{\"num\":2,\"den\":1}]]," ++
  "\"epsilon\":{\"num\":1,\"den\":2},\"alpha\":{\"num\":1,\"den\":17}," ++
  "\"L1\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":2,\"den\":7}," ++
  "{\"num\":1,\"den\":1}]],\"D1\":[{\"num\":7,\"den\":4},{\"num\":19,\"den\":14}]," ++
  "\"L2\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":-2,\"den\":25}," ++
  "{\"num\":1,\"den\":1}]],\"D2\":[{\"num\":25,\"den\":34},{\"num\":19,\"den\":25}]}"

#guard (Cert.verifyCTLyapunovJson msdJson).toBool
#guard Cert.certKind msdJson == .ok "ctlti-lyapunov"
-- A zero decay rate is rejected.
#guard (Cert.verifyCTLyapunovJson (msdJson.replace "\"alpha\":{\"num\":1,\"den\":17}"
  "\"alpha\":{\"num\":0,\"den\":1}") matches .error "alpha must be > 0")

end Englib.Tests
