/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Exp.Defs

/-!
# The Guccione law of passive myocardium: definitions

The definitions of `Englib.Biomedical.Guccione` (see there for what they mean), over `Rat`, with
rational bounds of the exponential, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400303`
-/

@[expose] public section

namespace Englib.Guccione

/-- A 3 × 3 matrix of rationals, in fibre coordinates (`e₁` along the fibres). -/
abbrev M3 := Fin 3 → Fin 3 → Rat

/-- The parameters of the law: `C` (stress units) and the dimensionless `b_f`, `b_t`, `b_fs`. -/
structure Params where
  /-- The stiffness `C`. -/
  C : Rat
  /-- Fibre exponent `b_f`. -/
  bf : Rat
  /-- Transverse exponent `b_t`. -/
  bt : Rat
  /-- Fibre–transverse shear exponent `b_fs`. -/
  bfs : Rat

/-- The coefficient of `E_ij²` in `Q`: `b_f` for `(1, 1)`, `b_fs` when one index is the fibre
direction, `b_t` otherwise (Land et al. 2015, Eq. (2.5)). -/
def coef (P : Params) (i j : Fin 3) : Rat :=
  if i = 0 ∧ j = 0 then P.bf else if i = 0 ∨ j = 0 then P.bfs else P.bt

/-- The Green–Lagrange strain `E = (Fᵀ F − I) / 2`. -/
def strain (F : M3) (i j : Fin 3) : Rat :=
  ((List.ofFn fun k : Fin 3 => F k i * F k j).sum - (if i = j then 1 else 0)) / 2

/-- `Q = Σ_ij coef_ij E_ij²` (Land et al. 2015, Eq. (2.5)). -/
def qOf (P : Params) (E : M3) : Rat :=
  (List.ofFn fun i : Fin 3 => (List.ofFn fun j : Fin 3 => coef P i j * E i j ^ 2).sum).sum

/-- The factor `C B_ij E_ij` of the stress `S_ij = C e^Q B_ij E_ij`. -/
def factor (P : Params) (E : M3) (i j : Fin 3) : Rat := P.C * coef P i j * E i j

/-- Lower bound of `S_ij = factor · e^Q`. -/
def stressLo (P : Params) (E : M3) (i j : Fin 3) : Rat :=
  let a := factor P E i j
  if 0 ≤ a then a * ExpBounds.expLoQ (qOf P E) else a * ExpBounds.expHiQ (qOf P E)

/-- Upper bound of `S_ij`. -/
def stressHi (P : Params) (E : M3) (i j : Fin 3) : Rat :=
  let a := factor P E i j
  if 0 ≤ a then a * ExpBounds.expHiQ (qOf P E) else a * ExpBounds.expLoQ (qOf P E)

/-- Lower bound of the strain energy `W = (C / 2) (e^Q − 1)` (for `C ≥ 0`). -/
def energyLo (P : Params) (E : M3) : Rat := P.C / 2 * (ExpBounds.expLoQ (qOf P E) - 1)

/-- Upper bound of `W` (for `C ≥ 0`). -/
def energyHi (P : Params) (E : M3) : Rat := P.C / 2 * (ExpBounds.expHiQ (qOf P E) - 1)

/-- The determinant of `F` (`J`, the volume ratio). -/
def det (F : M3) : Rat :=
  F 0 0 * (F 1 1 * F 2 2 - F 1 2 * F 2 1) - F 0 1 * (F 1 0 * F 2 2 - F 1 2 * F 2 0) +
    F 0 2 * (F 1 0 * F 2 1 - F 1 1 * F 2 0)

/-- The active stress `T_a f fᵀ` in fibre coordinates (Land et al. 2015, Eq. (2.13)): `T_a` on
the fibre component, `0` elsewhere. -/
def active (Ta : Rat) (i j : Fin 3) : Rat := if i = 0 ∧ j = 0 then Ta else 0

/-- **The stress check at a point**: every claimed `S_ij` is within `tol` of the whole interval
that holds the exact `C e^Q B_ij E_ij`, plus the active stress. -/
def StressOk (P : Params) (Ta : Rat) (F S : M3) (tol : Rat) : Prop :=
  ∀ i j : Fin 3, S i j - tol ≤ stressLo P (strain F) i j + active Ta i j ∧
    stressHi P (strain F) i j + active Ta i j ≤ S i j + tol

instance (P : Params) (Ta : Rat) (F S : M3) (tol : Rat) : Decidable (StressOk P Ta F S tol) := by
  unfold StressOk; infer_instance

/-! ### Uniaxial fibre stretch of an incompressible block -/

/-- The fibre strain `E₁₁ = (λ² − 1) / 2` of the stretch `F = diag(λ, μ, μ)`, `μ² = 1/λ`. -/
def uniE1 (lam : Rat) : Rat := (lam ^ 2 - 1) / 2

/-- The cross-fibre strains `E₂₂ = E₃₃ = (1/λ − 1) / 2`. -/
def uniE2 (lam : Rat) : Rat := (1 / lam - 1) / 2

/-- `Q` of the uniaxial stretch: `b_f E₁₁² + 2 b_t E₂₂²`. -/
def uniQ (P : Params) (lam : Rat) : Rat := P.bf * uniE1 lam ^ 2 + 2 * P.bt * uniE2 lam ^ 2

/-- The factor of `e^Q` in the nominal fibre stress: `λ C (b_f E₁₁ − b_t E₂₂ / λ³)`. -/
def uniFactor (P : Params) (lam : Rat) : Rat :=
  lam * P.C * (P.bf * uniE1 lam - P.bt * uniE2 lam / lam ^ 3)

/-- Lower bound of the nominal fibre stress `λ (C e^Q (b_f E₁₁ − b_t E₂₂/λ³) + T_a)`. -/
def uniLo (P : Params) (Ta lam : Rat) : Rat :=
  let a := uniFactor P lam
  (if 0 ≤ a then a * ExpBounds.expLoQ (uniQ P lam) else a * ExpBounds.expHiQ (uniQ P lam)) +
    lam * Ta

/-- Upper bound of the nominal fibre stress. -/
def uniHi (P : Params) (Ta lam : Rat) : Rat :=
  let a := uniFactor P lam
  (if 0 ≤ a then a * ExpBounds.expHiQ (uniQ P lam) else a * ExpBounds.expLoQ (uniQ P lam)) +
    lam * Ta

end Englib.Guccione
