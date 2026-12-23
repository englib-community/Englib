/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Chemical.PackedBed.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Flow through a packed bed (Ergun)

Pressure drop per length of a fluid through a bed of particles: a viscous part and an inertial part.

## Main definitions

* `PackedBed.gradient`: `a μ (1 - ε)² v / (ε³ d²) + b (1 - ε) ρ v² / (ε³ d)`.
* `PackedBed.ergunA`, `PackedBed.ergunB`: the usual constants 150 and 1.75 (as in the public
  Los Alamos report LA-UR-24-32687, OSTI 2584680, Section 3.5, Eq. (18)).

## Main statements

* `PackedBed.gradient_nonneg`: the pressure falls along the flow.
* `PackedBed.gradient_mono`: **more flow, more pressure drop**.

## Implementation notes

Empirical; `a` and `b` are parameters because other fits exist. Spheres of one size are assumed in
`d`.

## Tags

Ergun, packed bed, porous media, pressure drop

## Summary

- Contents: flow through a bed of particles
- Results: pressure drop never falls when the flow rises

## Field

ANZSRC 2020 `400406`
-/

@[expose] public section

namespace Englib

namespace PackedBed

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Pressure drop per length (Pa/m): constants `a`, `b`, viscosity `μ` (Pa s), density `ρ`
(kg/m³), void fraction `ε`, particle size `d` (m), superficial speed `v` (m/s). -/
def gradient (a b μ ρ ε d v : K) : K :=
  a * μ * (1 - ε) ^ 2 * v / (ε ^ 3 * d ^ 2) + b * (1 - ε) * ρ * v ^ 2 / (ε ^ 3 * d)

/-- The checker's `gradientQ` (over `ℚ`, in `Defs`) is `gradient`. -/
theorem gradientQ_eq (a b μ ρ ε d v : ℚ) :
    gradientQ a b μ ρ ε d v = gradient a b μ ρ ε d v := rfl

/-- **More flow, more pressure drop.** -/
theorem gradient_mono {a b μ ρ ε d v v' : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (hρ : 0 ≤ ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < d) (hv : 0 ≤ v) (h : v ≤ v') :
    gradient a b μ ρ ε d v ≤ gradient a b μ ρ ε d v' := by
  unfold gradient
  have h1 : a * μ * (1 - ε) ^ 2 * v ≤ a * μ * (1 - ε) ^ 2 * v' :=
    mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg ha hμ) (sq_nonneg _))
  have h2 : b * (1 - ε) * ρ * v ^ 2 ≤ b * (1 - ε) * ρ * v' ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h 2)
      (mul_nonneg (mul_nonneg hb (by linarith)) hρ)
  exact add_le_add (div_le_div_of_nonneg_right h1 (by positivity))
    (div_le_div_of_nonneg_right h2 (by positivity))

/-- The pressure falls along the flow. -/
theorem gradient_nonneg {a b μ ρ ε d v : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (hρ : 0 ≤ ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < d) (hv : 0 ≤ v) : 0 ≤ gradient a b μ ρ ε d v := by
  have := gradient_mono ha hb hμ hρ hε hε1 hd le_rfl hv
  simpa [gradient] using this

end PackedBed

end Englib
