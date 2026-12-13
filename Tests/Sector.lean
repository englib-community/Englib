/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Sector nonlinearities (circle criterion)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Sector nonlinearities (circle criterion) -/

/-- `x[k+1] = x/2 + φ/4`, `y = x`, with `φ` anywhere in the sector `[0, 1]`. -/
def halfLure : Lure ℚ (Fin 1) (Fin 1) := ⟨!![1/2], !![1/4], !![1]⟩

/-- `P = 1`, `ε = 1/2`, `ρ = 3/4`, `τ = 1/2`; the sector matrix
`[[1/2, −3/8], [−3/8, 7/16]] = L diag(1/2, 5/32) Lᵀ` with `L = [[1, 0], [−3/4, 1]]`. -/
def halfSector : Lure.SectorCert (Fin 1) (Fin 1) ℚ where
  P := 1
  eps := 1/2
  rho := 3/4
  tau := ![1/2]
  a := ![0]
  b := ![1]
  L₁ := 1
  D₁ := ![1/2]
  L₂ := Matrix.fromBlocks !![1] 0 !![-3/4] !![1]
  D₂ := Sum.elim ![1/2] ![5/32]

/-- Kernel-checked validity. -/
theorem halfSector_valid : halfSector.Valid halfLure := by decide +kernel

open Matrix in
/-- Hence every motion goes to zero, for every nonlinearity in the sector. -/
example {x : ℕ → Fin 1 → ℚ} {φ : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 1) = halfLure.step (x k) (φ k))
    (hφ : ∀ k i, InSector (halfSector.a i) (halfSector.b i) ((halfLure.C *ᵥ x k) i) (φ k i)) :
    Filter.Tendsto (fun k => x k 0) Filter.atTop (nhds 0) :=
  halfSector_valid.tendsto_zero hx hφ 0

/-- A faster claimed decay, `ρ = 1/2`, is refused. -/
example : ¬ ({ halfSector with rho := 1/2 } : Lure.SectorCert (Fin 1) (Fin 1) ℚ).Valid halfLure :=
  by decide +kernel

/-- In continuous time: `ẋ = −x − φ`, `y = x`, with `φ` anywhere in the sector `[0, 1]`. -/
def decayLure : Lure ℚ (Fin 1) (Fin 1) := ⟨!![-1], !![-1], !![1]⟩

/-- `P = 1`, `ε = 1/2`, `α = 1/2`, `τ = 2`: the continuous sector matrix is
`[[2 − 2α, 1 − τ/2], [·, τ]] = diag(1, 2)`. -/
def decaySector : Lure.CTSectorCert (Fin 1) (Fin 1) ℚ where
  P := 1
  eps := 1/2
  alpha := 1/2
  tau := ![2]
  a := ![0]
  b := ![1]
  L₁ := 1
  D₁ := ![1/2]
  L₂ := 1
  D₂ := Sum.elim ![1] ![2]

/-- Kernel-checked validity. -/
theorem decaySector_valid : decaySector.Valid decayLure := by decide +kernel

open Matrix in
/-- Hence every real motion goes to zero, for every nonlinearity in the sector. -/
example {x : ℝ → Fin 1 → ℝ} {φ : ℝ → Fin 1 → ℝ}
    (hx : ∀ t, HasDerivAt x (decayLure.castRat.step (x t) (φ t)) t)
    (hφ : ∀ t i, InSector (decaySector.castRat.a i) (decaySector.castRat.b i)
      ((decayLure.castRat.C *ᵥ x t) i) (φ t i)) :
    Filter.Tendsto (fun t => x t 0) Filter.atTop (nhds 0) :=
  decaySector_valid.map_rat.tendsto_zero hx hφ 0

/-- A faster claimed decay, `α = 3/2`, is refused. -/
example : ¬ ({ decaySector with alpha := 3/2 } : Lure.CTSectorCert (Fin 1) (Fin 1) ℚ).Valid
    decayLure := by decide +kernel

/-- The Popov criterion for the same loop, `ẋ = −x − f(x)` with a fixed continuous `f` in
`[0, 1]`: `P = 1`, `η = 1/2`, `τ = 3`, `α = 1/3`. Then `Q = 3/2` and the Popov matrix is
`[[2 − 2αQ, 1 + η − τ/2], [·, τ + 2η]] = diag(1, 4)`. -/
def decayPopov : Lure.PopovCert (Fin 1) (Fin 1) ℚ where
  P := 1
  eps := 1/2
  alpha := 1/3
  eta := ![1/2]
  tau := ![3]
  k := ![1]
  L₁ := 1
  D₁ := ![1/2]
  L₂ := 1
  D₂ := Sum.elim ![1] ![4]

/-- Kernel-checked validity. -/
theorem decayPopov_valid : decayPopov.Valid decayLure := by decide +kernel

open Matrix in
/-- Hence every real motion goes to zero, for every continuous `f` in the sector. -/
example {f : Fin 1 → ℝ → ℝ} (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i s, InSector 0 (decayPopov.castRat.k i) s (f i s)) {x : ℝ → Fin 1 → ℝ}
    (hx : ∀ t, HasDerivAt x
      (decayLure.castRat.step (x t) (fun i => f i ((decayLure.castRat.C *ᵥ x t) i))) t) :
    Filter.Tendsto (fun t => x t 0) Filter.atTop (nhds 0) :=
  decayPopov_valid.map_rat.tendsto_zero hfc hf hx 0

/-- A faster claimed decay, `α = 1`, is refused. -/
example : ¬ ({ decayPopov with alpha := 1 } : Lure.PopovCert (Fin 1) (Fin 1) ℚ).Valid
    decayLure := by decide +kernel

/-! ## Contraction -/

/-- The identity has every slope equal to `1`, so in `[0, 1]`. -/
example : Contraction.SlopeIn (0 : ℚ) 1 id := fun u v => by
  simp only [InSector, id]
  nlinarith [sq_nonneg (u - v)]

/-- A saturation at `±1` has every slope in `[0, 1]`. -/
example : Contraction.SlopeIn (0 : ℚ) 1 (fun y => max (-1) (min 1 y)) := fun u v => by
  simp only [InSector]
  rcases le_total u 1 with hu | hu <;> rcases le_total (-1) u with hu' | hu' <;>
  rcases le_total v 1 with hv | hv <;> rcases le_total (-1) v with hv' | hv' <;>
  simp [*] <;>
  nlinarith

end Englib.Tests
