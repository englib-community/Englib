/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Energy gain (bounded-real lemma)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Energy gain (bounded-real lemma) -/

/-- `x[k+1] = x[k]/2 + w[k]`, `z[k] = x[k]`: its energy gain is `2` (the peak of
`1/(z − 1/2)` on the unit circle, at `z = 1`). -/
def halfPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) := ⟨!![1/2], !![1], !![1], !![0]⟩

/-- A certificate for `γ² = 5`: `P = 2`, and the bounded-real matrix
`[[1/2, −1], [−1, 3]] = L diag(1/2, 1) Lᵀ` with `L = [[1, 0], [−2, 1]]`. -/
def halfBR : StateSpace.BoundedRealCert (Fin 1) (Fin 1) ℚ where
  P := !![2]
  gamma2 := 5
  L₀ := !![1]
  D₀ := ![2]
  L := Matrix.fromBlocks !![1] !![0] !![-2] !![1]
  D := Sum.elim ![1/2] ![1]

/-- Kernel-checked validity. -/
theorem halfBR_valid : halfBR.Valid halfPlant := by decide +kernel

/-- Hence, from rest, `Σ z² ≤ 5 Σ w²` for every disturbance and every horizon. -/
example (w : ℕ → Fin 1 → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, halfPlant.outputs 0 w k ⬝ᵥ halfPlant.outputs 0 w k ≤
      5 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k :=
  halfBR_valid.gain_le w N

/-- The same `P` does not prove a gain below the true one, `γ² = 3`. -/
example : ¬ ({ halfBR with gamma2 := 3 } : StateSpace.BoundedRealCert (Fin 1) (Fin 1) ℚ).Valid
    halfPlant := by decide +kernel

/-! ## Small-gain theorem -/

/-- A static gain `z = w/3`, without states. -/
def thirdGain : StateSpace ℚ (Fin 0) (Fin 1) (Fin 1) := ⟨0, 0, 0, !![1/3]⟩

/-- Its energy gain is `1/3`: `γ² = 1/9`, the bounded-real matrix is `1/9 − 1/9 = 0`. -/
def thirdBR : StateSpace.BoundedRealCert (Fin 0) (Fin 1) ℚ where
  P := 0
  gamma2 := 1/9
  L₀ := 0
  D₀ := 0
  L := 1
  D := 0

/-- Kernel-checked validity. -/
theorem thirdBR_valid : thirdBR.Valid thirdGain := by decide +kernel

/-- `halfPlant` in a loop with `thirdGain` (`5 · 1/9 < 1`): from rest, without outside inputs,
`(4/9) Σ z₁² ≤ 0`, so the outputs stay zero. -/
example {w₁ w₂ : ℕ → Fin 1 → ℚ} (h₁ : ∀ k, w₁ k = thirdGain.outputs 0 w₂ k)
    (h₂ : ∀ k, w₂ k = halfPlant.outputs 0 w₁ k) (N : ℕ) :
    (1 - 5 * (1/9)) * ∑ k ∈ Finset.range N, halfPlant.outputs 0 w₁ k ⬝ᵥ
      halfPlant.outputs 0 w₁ k ≤ 0 := by
  have := StateSpace.small_gain_free halfBR_valid thirdBR_valid (by decide) 0 0 h₁ h₂ N
  simpa [halfBR, thirdBR, quadForm] using this

/-- `ẋ = −x + w`, `z = x`: its energy gain is `1` (the peak of `1/(s + 1)`, at `s = 0`). -/
def lagPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) := ⟨!![-1], !![1], !![1], !![0]⟩

/-- A continuous certificate for `γ² = 2`: `P = 1`, and the bounded-real matrix
`[[1, −1], [−1, 2]] = L diag(1, 1) Lᵀ` with `L = [[1, 0], [−1, 1]]`. -/
def lagBR : StateSpace.CTBoundedRealCert (Fin 1) (Fin 1) ℚ where
  P := !![1]
  gamma2 := 2
  L₀ := !![1]
  D₀ := ![1]
  L := Matrix.fromBlocks !![1] !![0] !![-1] !![1]
  D := Sum.elim ![1] ![1]

/-- Kernel-checked validity. -/
theorem lagBR_valid : lagBR.Valid lagPlant := by decide +kernel

/-- The same `P` does not prove a gain below the true one, `γ² = 1/2`. -/
example : ¬ ({ lagBR with gamma2 := 1/2 } :
    StateSpace.CTBoundedRealCert (Fin 1) (Fin 1) ℚ).Valid lagPlant := by decide +kernel

/-! ## `H₂` norm -/

/-- An `H₂` certificate for `x[k+1] = x[k]/2 + w[k]`, `z = x`: the impulse response is
`0, 1, 1/2, 1/4, …`, of energy `1 + 1/4 + 1/16 + … = 4/3`, met exactly by `P = 4/3`
(`P − P/4 − 1 = 0`). -/
def halfH2 : StateSpace.H2Cert (Fin 1) ℚ where
  P := !![4/3]
  nu := 4/3
  L₀ := !![1]
  D₀ := ![4/3]
  L := !![1]
  D := ![0]

/-- Kernel-checked validity. -/
theorem halfH2_valid : halfH2.Valid halfPlant := by decide +kernel

/-- A bound below the true squared norm `4/3` is refused. -/
example : ¬ ({ halfH2 with nu := 1 } : StateSpace.H2Cert (Fin 1) ℚ).Valid halfPlant := by
  decide +kernel

/-! ## Position control (servo) -/

/-- States, then commands, then loads, as `0, 1, 2`. -/
def servoIdx : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

/-- The servo `x⁺ = x + u + d` with `u = u_ff + δ − (x − r)/2`: the error follows
`e⁺ = e/2 + δ + d`. With `V = e²`, `λ = 1/2`, `κ = 4` and `μ = 1/8`, the ellipsoid `e² ≤ 1` is
invariant and gives the following error `|e| ≤ 1`. -/
def halfServo : StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1) ℚ where
  P := !![1]
  lam := 1/2
  kappa := 4
  mu := 1/8
  L := fun i j => !![1, 0, 0; -2, 1, 0; -2, -1, 1] (servoIdx i) (servoIdx j)
  D := fun i => ![1/4, 2, 0] (servoIdx i)
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks (fun _ _ => 1) 0 (fun _ _ => 1) !![1]
  Db := fun _ => Sum.elim (fun _ => 1) (fun _ => 0)

/-- Kernel-checked validity for the error system. -/
theorem halfServo_valid :
    halfServo.Valid (StateSpace.servoError !![1] !![1] !![-1/2] (Matrix.fromCols !![1] !![1])) :=
  by decide +kernel

/-- Larger loads (`μ = 1/4`) are refused. -/
example : ¬ ({ halfServo with mu := 1/4 } :
    StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1) ℚ).Valid
    (StateSpace.servoError !![1] !![1] !![-1/2] (Matrix.fromCols !![1] !![1])) := by
  decide +kernel

/-- An `H₂` certificate for `ẋ = −x + w`, `z = x`: the impulse response `e^{−t}` has energy
`1/2`, met by `P = 1/2` (`2P − 1 = 0`). -/
def lagH2 : StateSpace.CTH2Cert (Fin 1) ℚ where
  P := !![1/2]
  nu := 1/2
  L₀ := !![1]
  D₀ := ![1/2]
  L := !![1]
  D := ![0]

/-- Kernel-checked validity. -/
theorem lagH2_valid : lagH2.Valid lagPlant := by decide +kernel

/-! ## Passivity -/

/-- A passivity certificate for `ẋ = −x + w`, `z = x` with output excess `ρ = 2`: `P = 1`
makes the passivity matrix `[[2 − ρ, 1 − P], [1 − P, 0]]` exactly zero. -/
def lagPas : StateSpace.CTPassivityCert (Fin 1) (Fin 1) ℚ where
  P := !![1]
  nu := 0
  rho := 2
  L₀ := !![1]
  D₀ := ![1]
  L := 1
  D := 0

/-- Kernel-checked validity. -/
theorem lagPas_valid : lagPas.Valid lagPlant := by decide +kernel

/-- An output excess larger than the true one, `ρ = 3`, is refused. -/
example : ¬ ({ lagPas with rho := 3 } :
    StateSpace.CTPassivityCert (Fin 1) (Fin 1) ℚ).Valid lagPlant := by decide +kernel

/-- `x[k+1] = x[k]/2 + w[k]`, `z[k] = x[k]/4 + w[k]`: a digital filter with a direct term. -/
def filterPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) := ⟨!![1/2], !![1], !![1/4], !![1]⟩

/-- A passivity certificate with input excess `ν = 1`: `P = 1/2` makes the passivity matrix
`[[3P/4, 1/4 − P/2], [1/4 − P/2, 1 − P]] = diag(3/8, 1/2)`. -/
def filterPas : StateSpace.PassivityCert (Fin 1) (Fin 1) ℚ where
  P := !![1/2]
  nu := 1
  rho := 0
  L₀ := !![1]
  D₀ := ![1/2]
  L := 1
  D := Sum.elim ![3/8] ![1/2]

/-- Kernel-checked validity. -/
theorem filterPas_valid : filterPas.Valid filterPlant := by decide +kernel

/-- Hence, from rest, `Σ w² ≤ 2 Σ w z` for every input and every horizon. -/
example (w : ℕ → Fin 1 → ℚ) (N : ℕ) :
    1 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k +
        0 * ∑ k ∈ Finset.range N, filterPlant.outputs 0 w k ⬝ᵥ filterPlant.outputs 0 w k ≤
      2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ filterPlant.outputs 0 w k :=
  filterPas_valid.passive w N

/-- An input excess above the true limit `5/3`, `ν = 2`, is refused. -/
example : ¬ ({ filterPas with nu := 2 } :
    StateSpace.PassivityCert (Fin 1) (Fin 1) ℚ).Valid filterPlant := by decide +kernel

/-! ## Dwell time -/

/-- Two modes `x[k+1] = x[k]/2` with the Lyapunov weights `P₀ = 1`, `P₁ = 2`: each step
shrinks `V` by `λ = 1/4`, a switch costs at most `jump = 2`, and `2 · (1/4)¹ < 1`, so a dwell
time of one step suffices. -/
def dwellCert : StateSpace.DwellTimeCert (Fin 2) (Fin 1) ℚ where
  P := ![!![1], !![2]]
  eps := 1
  lam := 1/4
  jump := 2
  dwell := 1
  L₁ := fun _ => 1
  D₁ := ![![0], ![1]]
  L₂ := fun _ => 1
  D₂ := fun _ => ![0]
  L₃ := fun _ _ => 1
  D₃ := fun a _ => if a = 0 then ![0] else ![3]

/-- The modes of `dwellCert`. -/
def dwellModes : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ := fun _ => !![1/2]

/-- Kernel-checked validity. -/
theorem dwellCert_valid : dwellCert.Valid dwellModes := by decide +kernel

open Matrix in
/-- Hence `V(x[k]) ≤ 2 · (1/2)ᵏ V(x[0])` for every switching sequence. -/
example {s : ℕ → Fin 2} {x : ℕ → Fin 1 → ℚ} (hx : ∀ k, x (k + 1) = dwellModes (s k) *ᵥ x k)
    (hs : HasDwellTime s dwellCert.dwell) (k : ℕ) :
    quadForm (dwellCert.P (s k)) (x k) ≤
      dwellCert.jump * dwellCert.theta ^ (k / dwellCert.dwell) *
        quadForm (dwellCert.P (s 0)) (x 0) :=
  dwellCert_valid.decay_of_dwell hx hs k

/-- A cheaper switch, `jump = 3/2`, is refused (`3/2 · P₀ − P₁ < 0`). -/
example : ¬ ({ dwellCert with jump := 3/2 } :
    StateSpace.DwellTimeCert (Fin 2) (Fin 1) ℚ).Valid dwellModes := by decide +kernel

/-- A slower decay, `λ = 1/2`, with the same dwell time is refused (`2 · 1/2 = 1`). -/
example : ¬ ({ dwellCert with lam := 1/2 } :
    StateSpace.DwellTimeCert (Fin 2) (Fin 1) ℚ).Valid dwellModes := by decide +kernel

/-- `x[k+1] = x[k]/2 + w[k]` in two modes with `V₀ = x²` and `V₁ = 2x²` (`λ = 1/2`,
`jump = 2`, `κ = 4`), switches at least 2 steps apart and `|w|² ≤ 1/16`: from `V ≤ 1`, `V`
stays below 2 (`κμ = 1/4 = (1 − 1/2)(1 − 2 · 1/4) · 1`, the rule holds with equality). -/
def ddCert : StateSpace.DisturbedDwellCert (Fin 2) (Fin 1) (Fin 1) ℚ where
  P := fun m => if m = 0 then !![1] else !![2]
  eps := 1/2
  lam := 1/2
  kappa := 4
  mu := 1/16
  jump := 2
  level := 1
  dwell := 2
  L₁ := fun _ => 1
  D₁ := fun m => if m = 0 then ![1/2] else ![3/2]
  L := fun _ => Matrix.fromBlocks 1 0 !![-2] 1
  D := fun m => if m = 0 then Sum.elim ![1/4] ![2] else Sum.elim ![1/2] ![0]
  L₃ := fun _ _ => 1
  D₃ := fun a _ => if a = 0 then ![0] else ![3]

/-- Kernel-checked validity. -/
theorem ddCert_valid : ddCert.Valid (fun _ => halfPlant) := by decide +kernel

open Matrix in
/-- Hence `V(x[k]) ≤ 2` at every step, for every such switching and disturbance. -/
example {s : ℕ → Fin 2} {x : ℕ → Fin 1 → ℚ} {w : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 1) = halfPlant.step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ ddCert.mu)
    (hs : HasDwellTime s ddCert.dwell) (h0 : quadForm (ddCert.P (s 0)) (x 0) ≤ ddCert.level)
    (k : ℕ) : quadForm (ddCert.P (s k)) (x k) ≤ ddCert.jump * ddCert.level :=
  ddCert_valid.bound hx hw hs h0 k

/-- A larger disturbance, `μ = 1/8`, is refused (`κμ = 1/2 > 1/4`). -/
example : ¬ ({ ddCert with mu := 1/8 } :
    StateSpace.DisturbedDwellCert (Fin 2) (Fin 1) (Fin 1) ℚ).Valid (fun _ => halfPlant) := by
  decide +kernel

/-- Faster switching, `dwell = 1`, is refused (`2 · 1/2 = 1` leaves no room). -/
example : ¬ ({ ddCert with dwell := 1 } :
    StateSpace.DisturbedDwellCert (Fin 2) (Fin 1) (Fin 1) ℚ).Valid (fun _ => halfPlant) := by
  decide +kernel

/-! ## Invariant ellipsoids -/

/-- `x[k+1] = x[k]/2 + w[k]` with `|w|² ≤ 1/4`: the interval `x² ≤ 1` is invariant
(`P = 1`, `λ = 1/2`, `κ = 2`), and the limit `x² ≤ 1` holds in it. The invariance matrix is
`[[1/4, −1/2], [−1/2, 1]]`, the limit matrix `[[1, 1], [1, 1]]`, both singular. -/
def halfIE : StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ where
  P := !![1]
  lam := 1/2
  kappa := 2
  mu := 1/4
  L := Matrix.fromBlocks 1 0 !![-2] 1
  D := Sum.elim ![1/4] ![0]
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  Db := fun _ => Sum.elim (fun _ => 1) ![0]

/-- Kernel-checked validity. -/
theorem halfIE_valid : halfIE.Valid halfPlant := by decide +kernel

open Matrix in
/-- From every start between `−1` and `1` (the convex hull of the two ends, both on the
boundary `x² = 1`), the limit `x² ≤ 1` holds at every step. -/
example {x₀ : Fin 1 → ℚ} (hx : x₀ ∈ convexHull ℚ {![1], ![-1]}) {w : ℕ → Fin 1 → ℚ}
    (hw : ∀ k, w k ⬝ᵥ w k ≤ halfIE.mu) (k : ℕ) :
    (halfIE.H 0 ⬝ᵥ halfPlant.traj x₀ w k) ^ 2 ≤ halfIE.b2 0 :=
  halfIE_valid.limit_le_of_mem_convexHull (S := {![1], ![-1]})
    (by rintro s (rfl | rfl) <;> decide +kernel) hx hw 0 k

/-- Hence, from `x₀² ≤ 1` and `|w[k]|² ≤ 1/4`, `x[k]² ≤ 1` at every step. -/
example {x₀ : Fin 1 → ℚ} (h0 : quadForm halfIE.P x₀ ≤ 1) {w : ℕ → Fin 1 → ℚ}
    (hw : ∀ k, w k ⬝ᵥ w k ≤ halfIE.mu) (k : ℕ) :
    (halfIE.H 0 ⬝ᵥ halfPlant.traj x₀ w k) ^ 2 ≤ halfIE.b2 0 :=
  halfIE_valid.limit_le h0 hw 0 k

/-- A larger disturbance, `μ = 1/2`, is refused (`λ + κ μ = 3/2 > 1`). -/
example : ¬ ({ halfIE with mu := 1/2 } :
    StateSpace.InvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ).Valid halfPlant := by
  decide +kernel

/-- Two modes `x[k+1] = ±x[k]/2 + w[k]` with `|w|² ≤ 1/4`: the interval `x² ≤ 1` is invariant
whatever the sign at each step (`P = 1`, `λ = 1/2`, `κ = 2`), and `x² ≤ 1` holds in it. -/
def swIE : StateSpace.SwitchedInvariantEllipsoidCert (Fin 2) (Fin 1) (Fin 1) (Fin 1) ℚ where
  P := !![1]
  lam := 1/2
  kappa := 2
  mu := 1/4
  L := ![Matrix.fromBlocks 1 0 !![-2] 1, Matrix.fromBlocks 1 0 !![2] 1]
  D := fun _ => Sum.elim ![1/4] ![0]
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  Db := fun _ => Sum.elim (fun _ => 1) ![0]

/-- The modes of `swIE` (`C` and `D` unused). -/
def swModes : Fin 2 → StateSpace ℚ (Fin 1) (Fin 1) (Fin 1) :=
  ![⟨!![1/2], !![1], 0, 0⟩, ⟨!![-1/2], !![1], 0, 0⟩]

/-- Kernel-checked validity. -/
theorem swIE_valid : swIE.Valid swModes := by decide +kernel

/-- A larger disturbance, `μ = 1/2`, is refused. -/
example : ¬ ({ swIE with mu := 1/2 } :
    StateSpace.SwitchedInvariantEllipsoidCert (Fin 2) (Fin 1) (Fin 1) (Fin 1) ℚ).Valid
      swModes := by
  decide +kernel

/-- `ẋ = −x + w` with `|w|² ≤ 1`: `x² ≤ 1` is invariant (`P = 1`, `α = 1`, `κ = 1`); the
invariance matrix `[[1, −1], [−1, 1]]`. -/
def lagIE : StateSpace.CTInvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ where
  P := !![1]
  alpha := 1
  kappa := 1
  mu := 1
  L := Matrix.fromBlocks 1 0 !![-1] 1
  D := Sum.elim ![1] ![0]
  H := fun _ => ![1]
  b2 := fun _ => 1
  Lb := fun _ => Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  Db := fun _ => Sum.elim (fun _ => 1) ![0]

/-- Kernel-checked validity. -/
theorem lagIE_valid : lagIE.Valid lagPlant := by decide +kernel

/-- A tighter limit, `b² = 1/2`, is refused. -/
example : ¬ ({ lagIE with b2 := fun _ => 1/2 } :
    StateSpace.CTInvariantEllipsoidCert (Fin 1) (Fin 1) (Fin 1) ℚ).Valid lagPlant := by
  decide +kernel

/-- `x[k+1] = x[k]/2 + w[k]`, `|w[k]| ≤ 1/10`: `P = 4/3`, `ε = 1`, `ρ = 1/2`,
`η = 1/2` (so `ρ' = 3/4`, `γ = 1/75`, ultimate bound `x² ≤ 4/25`). -/
def halfJson (eta : String) : String :=
  "{\"kind\":\"dlti-lyapunov\",\"A\":[[{\"num\":1,\"den\":2}]],\"P\":[[{\"num\":4,\"den\":3}]]," ++
  "\"epsilon\":{\"num\":1,\"den\":1},\"rho\":{\"num\":1,\"den\":2}," ++
  "\"L1\":[[{\"num\":1,\"den\":1}]],\"D1\":[{\"num\":1,\"den\":3}]," ++
  "\"L2\":[[{\"num\":1,\"den\":1}]],\"D2\":[{\"num\":1,\"den\":3}]," ++
  "\"disturbance\":{\"bound\":[{\"num\":1,\"den\":10}],\"eta\":" ++ eta ++ "}}"

#guard match Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":2}") with
  | .ok V => V.disturbance.map (fun d => (d.2.1, d.2.2)) == some ((1 : ℚ) / 2, 1 / 75)
  | .error _ => false

-- Per state: `P⁻¹ = 3/4`, so the ultimate bound tightens from `x² ≤ 4/25` to `x² ≤ 3/25`.
#guard match Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":2}") with
  | .ok V => V.n == 1 && (List.finRange V.n).all fun i => V.Pinv i i == 3 / 4
  | .error _ => false

-- `η = 1` gives `(1 + η) ρ = 1`: rejected.
#guard !(Cert.verifyLyapunovJson (halfJson "{\"num\":1,\"den\":1}")).toBool

end Englib.Tests
