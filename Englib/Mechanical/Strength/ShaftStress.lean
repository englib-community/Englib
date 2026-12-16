/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.RatAbs
public import Englib.Mechanical.Strength.ShaftStress.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Round shafts under bending, torsion and axial force: the von Mises stress everywhere

A section of a round shaft, solid or hollow (outer diameter `d`, inner diameter `dᵢ`, `0` for a
solid shaft), carries an axial force `N`, a bending moment `M` and a torque `T`. In the elastic
beam model the point at distance `r` from the axis and angle `θ` from the bending plane has the
normal stress `σ = N / A + M r cos θ / I` and the shear stress `τ = T r / J`, with
`A = π (d² − dᵢ²) / 4`, `I = π (d⁴ − dᵢ⁴) / 64`, `J = π (d⁴ − dᵢ⁴) / 32`. Its von Mises stress
squared is `σ² + 3 τ²` (`Strength.PlaneStress.misesSq` with `σ_y = 0`).

`ShaftStress.Check` is a test on rational numbers, with a rational lower bound of `π`; when it
passes, **the von Mises stress is at most the allowed stress at every point of the section**
(`ShaftStress.mises_le`), not only at the point a hand calculation picks.

## Main definitions

* `ShaftStress.Section`: diameters and loads of a section.
* `ShaftStress.normalAt`, `ShaftStress.shearAt`, `ShaftStress.misesSqAt`: stresses at a point.
* `ShaftStress.Check`: the test, for an allowed stress `σₐ` and a lower bound `πₗ ≤ π`.

## Main statements

* `ShaftStress.mises_le`: **if the test passes, `σ² + 3 τ² ≤ σₐ²` at every point of the
  section**.
* `ShaftStress.check_iff`: the test is the squared von Mises stress at the worst point, with
  `πₗ` for `π`.

## Implementation notes

Elastic, slender shaft; plane sections stay plane. Not covered: stress concentrations (shoulders,
keyways, grooves), shear from transverse forces, fatigue, buckling, deflection and vibration. The
allowed stress is the user's (a yield stress divided by a factor they choose); this module does
not say what it should be. Any consistent units: for example mm, N, N·mm and MPa.

## Tags

shaft, bending, torsion, von Mises, strength

## Summary

- Contents: round shafts, solid or hollow, under bending, torsion and axial force
- Results: **the von Mises stress is within the allowed stress at every point of a section**,
  from an exact test with a lower bound of `π`

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace ShaftStress

open Real

/-- A section of a round shaft: outer and inner diameters (`inner = 0` for a solid shaft),
axial force (positive in tension), bending moment and torque. -/
structure Section where
  /-- Outer diameter. -/
  outer : ℝ
  /-- Inner diameter (`0` for a solid shaft). -/
  inner : ℝ
  /-- Axial force. -/
  axial : ℝ
  /-- Bending moment. -/
  bending : ℝ
  /-- Torque. -/
  torque : ℝ

namespace Section

variable (s : Section)

/-- The area `π (d² − dᵢ²) / 4`. -/
noncomputable def area : ℝ := π * (s.outer ^ 2 - s.inner ^ 2) / 4

/-- The second moment of area `π (d⁴ − dᵢ⁴) / 64`. -/
noncomputable def inertia : ℝ := π * (s.outer ^ 4 - s.inner ^ 4) / 64

/-- The polar moment of area `π (d⁴ − dᵢ⁴) / 32`. -/
noncomputable def polar : ℝ := π * (s.outer ^ 4 - s.inner ^ 4) / 32

/-- The normal stress at distance `r` from the axis and angle `θ` from the bending plane. -/
noncomputable def normalAt (r θ : ℝ) : ℝ := s.axial / s.area + s.bending * r * cos θ / s.inertia

/-- The shear stress from the torque at distance `r` from the axis. -/
noncomputable def shearAt (r : ℝ) : ℝ := s.torque * r / s.polar

/-- The squared von Mises stress at a point: `σ² + 3 τ²`. -/
noncomputable def misesSqAt (r θ : ℝ) : ℝ := s.normalAt r θ ^ 2 + 3 * s.shearAt r ^ 2

end Section

/-- The numerator of the largest normal stress: `4 |N| (d² + dᵢ²) + 32 |M| d`; the stress is
this over `π (d⁴ − dᵢ⁴)`. -/
def normalNum {K : Type} [Field K] [LinearOrder K]
    (d di N M : K) : K := 4 * |N| * (d ^ 2 + di ^ 2) + 32 * |M| * d

/-- The numerator of the largest shear stress: `16 |T| d`; the stress is this over
`π (d⁴ − dᵢ⁴)`. -/
def shearNum {K : Type} [Field K] [LinearOrder K] (d T : K) : K :=
  16 * |T| * d

/-- **The test**: `0 ≤ dᵢ < d`, `0 < πₗ`, `0 ≤ σₐ`, and
`(4 |N| (d² + dᵢ²) + 32 |M| d)² + 3 (16 |T| d)² ≤ πₗ² (d⁴ − dᵢ⁴)² σₐ²`. -/
def Check (piLo allowed d di N M T : ℚ) : Prop :=
  0 ≤ di ∧ di < d ∧ 0 < piLo ∧ 0 ≤ allowed ∧
    normalNum d di N M ^ 2 + 3 * shearNum d T ^ 2 ≤
      piLo ^ 2 * (d ^ 4 - di ^ 4) ^ 2 * allowed ^ 2

instance (piLo allowed d di N M T : ℚ) : Decidable (Check piLo allowed d di N M T) := by
  unfold Check; infer_instance

/-- The section with rational data read as real numbers. -/
def ofRat (d di N M T : ℚ) : Section := ⟨d, di, N, M, T⟩

/-- **The test, read**: it says that the squared von Mises stress of the worst point, computed
with `πₗ` in place of `π`, is at most `σₐ²`. -/
theorem check_iff {piLo allowed d di N M T : ℚ} (hdi : 0 ≤ di) (hd : di < d) (hp : 0 < piLo) :
    normalNum d di N M ^ 2 + 3 * shearNum d T ^ 2 ≤ piLo ^ 2 * (d ^ 4 - di ^ 4) ^ 2 * allowed ^ 2
      ↔ (normalNum d di N M / (piLo * (d ^ 4 - di ^ 4))) ^ 2 +
          3 * (shearNum d T / (piLo * (d ^ 4 - di ^ 4))) ^ 2 ≤ allowed ^ 2 := by
  have h4 : 0 < d ^ 4 - di ^ 4 := by
    have : di ^ 4 < d ^ 4 := pow_lt_pow_left₀ hd hdi (by norm_num)
    linarith
  have hD : 0 < (piLo * (d ^ 4 - di ^ 4)) ^ 2 := by positivity
  rw [div_pow, div_pow, mul_div_assoc', ← add_div, div_le_iff₀ hD]
  constructor <;> intro h <;> nlinarith [h]

/-- **If the test passes with `πₗ ≤ π`, the von Mises stress is at most `σₐ` at every point of
the section**: for every distance `r` from the axis up to `d / 2` and every angle `θ`,
`σ² + 3 τ² ≤ σₐ²`. -/
theorem mises_le {piLo allowed d di N M T : ℚ} (hc : Check piLo allowed d di N M T)
    (hpi : (piLo : ℝ) ≤ π) {r θ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ d / 2) :
    (ofRat d di N M T).misesSqAt r θ ≤ (allowed : ℝ) ^ 2 := by
  obtain ⟨hdi, hd, hp, ha, hk⟩ := hc
  have hdiR : (0 : ℝ) ≤ di := by exact_mod_cast hdi
  have hdR : (di : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) ^ 2 - (di : ℝ) ^ 2 := by nlinarith
  have hs : (0 : ℝ) < (d : ℝ) ^ 2 + (di : ℝ) ^ 2 := by positivity
  have h4 : (0 : ℝ) < (d : ℝ) ^ 4 - (di : ℝ) ^ 4 := by nlinarith
  have hpR : (0 : ℝ) < piLo := by exact_mod_cast hp
  have hpi0 : 0 < π := pi_pos
  set D : ℝ := π * ((d : ℝ) ^ 4 - (di : ℝ) ^ 4) with hDdef
  have hD : 0 < D := by positivity
  -- The stresses over the common denominator `D`.
  have hn : (ofRat d di N M T).normalAt r θ =
      (4 * (N : ℝ) * ((d : ℝ) ^ 2 + (di : ℝ) ^ 2) + 64 * (M : ℝ) * r * cos θ) / D := by
    simp only [Section.normalAt, Section.area, Section.inertia, ofRat, hDdef]
    have e : (d : ℝ) ^ 4 - (di : ℝ) ^ 4 =
        ((d : ℝ) ^ 2 - (di : ℝ) ^ 2) * ((d : ℝ) ^ 2 + (di : ℝ) ^ 2) := by ring
    rw [e]
    field_simp
  have ht : (ofRat d di N M T).shearAt r = 32 * (T : ℝ) * r / D := by
    simp only [Section.shearAt, Section.polar, ofRat, hDdef]
    field_simp
  -- Bounds on the numerators.
  have hcos : |cos θ| ≤ 1 := abs_cos_le_one θ
  have hnb : |4 * (N : ℝ) * ((d : ℝ) ^ 2 + (di : ℝ) ^ 2) + 64 * (M : ℝ) * r * cos θ| ≤
      normalNum (d : ℝ) di N M := by
    unfold normalNum
    calc _ ≤ |4 * (N : ℝ) * ((d : ℝ) ^ 2 + (di : ℝ) ^ 2)| + |64 * (M : ℝ) * r * cos θ| :=
          abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos hs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0]
        norm_num
        have : |(M : ℝ)| * r * |cos θ| ≤ |(M : ℝ)| * (d / 2) * 1 := by
          gcongr
        nlinarith [abs_nonneg (M : ℝ)]
  have htb : |32 * (T : ℝ) * r| ≤ shearNum (d : ℝ) T := by
    unfold shearNum
    rw [abs_mul, abs_mul, abs_of_nonneg hr0]
    norm_num
    nlinarith [abs_nonneg (T : ℝ)]
  have hnn : 0 ≤ normalNum (d : ℝ) di N M := le_trans (abs_nonneg _) hnb
  have htn : 0 ≤ shearNum (d : ℝ) T := le_trans (abs_nonneg _) htb
  -- The rational test, read over the reals, with `πₗ ≤ π`.
  have hkR : normalNum (d : ℝ) di N M ^ 2 + 3 * shearNum (d : ℝ) T ^ 2 ≤
      (piLo : ℝ) ^ 2 * ((d : ℝ) ^ 4 - (di : ℝ) ^ 4) ^ 2 * (allowed : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hk
    simpa [normalNum, shearNum, Rat.cast_abs] using this
  have hpi2 : (piLo : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ hpR.le hpi 2
  have hkD : normalNum (d : ℝ) di N M ^ 2 + 3 * shearNum (d : ℝ) T ^ 2 ≤ D ^ 2 * allowed ^ 2 := by
    calc _ ≤ _ := hkR
      _ ≤ π ^ 2 * ((d : ℝ) ^ 4 - (di : ℝ) ^ 4) ^ 2 * (allowed : ℝ) ^ 2 := by gcongr
      _ = D ^ 2 * allowed ^ 2 := by rw [hDdef]; ring
  rw [Section.misesSqAt, hn, ht, div_pow, div_pow, mul_div_assoc', ← add_div,
    div_le_iff₀ (by positivity)]
  have e1 : (4 * (N : ℝ) * ((d : ℝ) ^ 2 + (di : ℝ) ^ 2) + 64 * (M : ℝ) * r * cos θ) ^ 2 ≤
      normalNum (d : ℝ) di N M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnb 2
  have e2 : (32 * (T : ℝ) * r) ^ 2 ≤ shearNum (d : ℝ) T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htb 2
  nlinarith [e1, e2, hkD]

/-- `piLo` is below `π`. -/
theorem piLo_le : (piLo : ℝ) ≤ π := by
  have := Real.pi_gt_d6
  unfold piLo
  push_cast
  linarith

/-- The checker's test (`CheckQ`, over `ℚ` without Mathlib) is `Check`. -/
theorem checkQ_iff (piLo allowed d di N M T : ℚ) :
    CheckQ piLo allowed d di N M T ↔ Check piLo allowed d di N M T := by
  simp only [CheckQ, Check, normalNumQ, normalNum, shearNumQ, shearNum, Rat.abs_eq_abs]

end ShaftStress

end Englib
