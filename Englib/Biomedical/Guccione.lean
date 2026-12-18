/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Biomedical.Guccione.Defs
public import Englib.Core.Elementary.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Guccione law of passive myocardium

The transversely isotropic strain energy of Guccione et al. (J. Biomech. Eng. 113 (1991)
42–55), the law of the cardiac mechanics benchmark of Land et al. (Proc. R. Soc. A 471 (2015)
20150641, Eqs. (2.4)–(2.5)):

  `W = (C / 2) (e^Q − 1)`,
  `Q = b_f E₁₁² + b_t (E₂₂² + E₃₃² + E₂₃² + E₃₂²) + b_fs (E₁₂² + E₂₁² + E₁₃² + E₃₁²)`,

with `E = (Fᵀ F − I) / 2` the Green–Lagrange strain in fibre coordinates (`e₁` along the fibres).
The second Piola–Kirchhoff stress of the law is `S = ∂W/∂E` (Land et al. 2015, Eq. (2.3)); in a
fully incompressible material a pressure term `−p C⁻¹` is added, which the law does not fix.
This file proves `∂W/∂E_ij = C e^Q B_ij E_ij`, with `B_ij` the coefficient of `E_ij²` in `Q`,
and bounds it with rationals, for the checker of `guccione-stress`.

Benchmark parameters (Land et al. 2015, Section 2(c)): problems 1 and 3, `C = 2` kPa,
`b_f = 8`, `b_t = 2`, `b_fs = 4`; problem 2, `C = 10` kPa, `b_f = b_t = b_fs = 1`.

## Main definitions

* `Guccione.Q`, `Guccione.W`: the law over `ℝ`, with the components of `E` independent.
* `Guccione.perturb`: `E` with one component `E_ij` moved by `s`.

## Main statements

* `Guccione.hasDerivAt_W`: **`∂W/∂E_ij = C e^Q B_ij E_ij`**.
* `Guccione.qOf_eq`: the checker's `Q` is `Q`.
* `Guccione.stress_mem`: **the checker's bounds hold the exact stress**.
* `Guccione.energy_mem`: the same for `W`.
* `Guccione.strain_stretch`, `Guccione.volume_stretch`, `Guccione.uniaxial_free`,
  `Guccione.nominal_eq`: **an incompressible block stretched along its fibres, lateral faces
  free, has the closed-form nominal stress `λ C e^Q (b_f E₁₁ − b_t E₂₂/λ³) + λ T_a`**, with the
  active tension `T_a` of Land et al. (2015, Eq. (2.13)).
* `Guccione.nominal_mem`: the checker's bounds hold it.

## Implementation notes

The derivative is taken with the nine components of `E` independent, as in Eq. (2.5), where
`E₂₃` and `E₃₂` appear separately. For a symmetric `E` the stress is symmetric. A law that
writes `Q` with engineering shear strains, or with `2 E₁₂²` instead of `E₁₂² + E₂₁²`, has
different constants; a code that mixes the two conventions gives shear stresses off by a factor
of 2 or 4.

## Tags

cardiac mechanics, myocardium, hyperelasticity, Guccione law, constitutive law, code
verification

## Summary

- Contents: the Guccione law of passive myocardium (cardiac mechanics benchmark)
- Results: **its stress is `C e^Q B_ij E_ij`**, bounded with rationals; closed-form uniaxial
  fibre stretch of an incompressible block, with active tension

## Field

ANZSRC 2020 `400303`
-/

@[expose] public section

noncomputable section

namespace Englib.Guccione

open Real

/-- `Q = Σ_ij B_ij E_ij²` over `ℝ`. -/
def Q (P : Params) (E : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, (coef P i j : ℝ) * E i j ^ 2

/-- The strain energy `W = (C / 2) (e^Q − 1)`. -/
def W (P : Params) (E : Fin 3 → Fin 3 → ℝ) : ℝ := (P.C : ℝ) / 2 * (exp (Q P E) - 1)

/-- `E` with the component `E_ij` moved by `s`. -/
def perturb (E : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) (s : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun a b => if a = i ∧ b = j then E a b + s else E a b

lemma Q_perturb (P : Params) (E : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) (s : ℝ) :
    Q P (perturb E i j s) = Q P E + coef P i j * ((E i j + s) ^ 2 - E i j ^ 2) := by
  have h : Q P (perturb E i j s) - Q P E =
      ∑ a, ∑ b, if a = i ∧ b = j then (coef P i j : ℝ) * ((E i j + s) ^ 2 - E i j ^ 2)
        else 0 := by
    unfold Q perturb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab; ring
    · ring
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, if a = i ∧ b = j then
      (coef P i j : ℝ) * ((E i j + s) ^ 2 - E i j ^ 2) else 0) =
      (coef P i j : ℝ) * ((E i j + s) ^ 2 - E i j ^ 2) := by
    simp only [ite_and]
    simp
  linarith

/-- **The stress of the law**: `∂W/∂E_ij = C e^Q B_ij E_ij`. -/
theorem hasDerivAt_W (P : Params) (E : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => W P (perturb E i j s))
      ((P.C : ℝ) * exp (Q P E) * coef P i j * E i j) 0 := by
  have hd : HasDerivAt (fun s => Q P E + coef P i j * ((E i j + s) ^ 2 - E i j ^ 2))
      (coef P i j * (2 * E i j)) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => E i j + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (E i j)
    have := ((h0.pow 2).sub_const (E i j ^ 2)).const_mul (coef P i j : ℝ)
    refine (this.const_add (Q P E)).congr_deriv ?_
    simp
  have he := (hd.exp.sub_const 1).const_mul ((P.C : ℝ) / 2)
  unfold W
  simp only [Q_perturb]
  refine he.congr_deriv ?_
  simp only [add_zero, sq, sub_self, mul_zero]
  ring

/-- **The checker's `Q` is `Q`.** -/
theorem qOf_eq (P : Params) (E : M3) : ((qOf P E : ℚ) : ℝ) = Q P (fun i j => (E i j : ℝ)) := by
  simp only [qOf, Q, List.sum_ofFn]
  push_cast
  rfl

/-- **The checker's bounds hold the exact stress** `C e^Q B_ij E_ij`. -/
theorem stress_mem (P : Params) (E : M3) (i j : Fin 3) :
    (stressLo P E i j : ℝ) ≤ (P.C : ℝ) * exp (Q P (fun a b => (E a b : ℝ))) * coef P i j * E i j ∧
      (P.C : ℝ) * exp (Q P (fun a b => (E a b : ℝ))) * coef P i j * E i j ≤ stressHi P E i j := by
  have lo := ExpBounds.expLo_le (qOf P E)
  have hi := ExpBounds.le_expHi (qOf P E)
  rw [qOf_eq] at lo hi
  have e : (P.C : ℝ) * exp (Q P (fun a b => (E a b : ℝ))) * coef P i j * E i j =
      (factor P E i j : ℝ) * exp (Q P (fun a b => (E a b : ℝ))) := by
    simp only [factor]; push_cast; ring
  rw [e]
  unfold stressLo stressHi
  simp only [ExpBounds.expLoQ_eq, ExpBounds.expHiQ_eq]
  split_ifs with ha
  · have ha' : (0 : ℝ) ≤ factor P E i j := by exact_mod_cast ha
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left lo ha', mul_le_mul_of_nonneg_left hi ha'⟩
  · have ha' : (factor P E i j : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 ha))
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hi ha', mul_le_mul_of_nonpos_left lo ha'⟩

/-- **The checker's bounds hold the exact strain energy**, for `C ≥ 0`. -/
theorem energy_mem (P : Params) (E : M3) (hC : 0 ≤ P.C) :
    (energyLo P E : ℝ) ≤ W P (fun a b => (E a b : ℝ)) ∧
      W P (fun a b => (E a b : ℝ)) ≤ energyHi P E := by
  have lo := ExpBounds.expLo_le (qOf P E)
  have hi := ExpBounds.le_expHi (qOf P E)
  rw [qOf_eq] at lo hi
  have hC0 : (0 : ℝ) ≤ P.C := by exact_mod_cast hC
  have hC' : (0 : ℝ) ≤ (P.C : ℝ) / 2 := by linarith
  unfold energyLo energyHi W
  simp only [ExpBounds.expLoQ_eq, ExpBounds.expHiQ_eq]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hC', mul_le_mul_of_nonneg_left (by linarith) hC'⟩

/-- The checker's strain is the Green–Lagrange strain `(Fᵀ F − I) / 2`. -/
theorem strain_eq (F : M3) (i j : Fin 3) :
    ((strain F i j : ℚ) : ℝ) =
      ((∑ k, (F k i : ℝ) * F k j) - (if i = j then 1 else 0)) / 2 := by
  simp only [strain, List.sum_ofFn]
  push_cast
  split_ifs <;> simp

/-! ### Uniaxial fibre stretch of an incompressible block

A block of incompressible Guccione material stretched by `λ` along the fibres, its other faces
free of traction, deforms homogeneously by `F = diag(λ, μ, μ)` with `μ² = 1/λ` (`J = 1`). The
total second Piola–Kirchhoff stress of an incompressible material is
`T = ∂W/∂E + T_a e₁e₁ᵀ − p C⁻¹` (`p` the Lagrange multiplier of `J = 1`; `T_a` the active
tension of Land et al. 2015, Eq. (2.13)). A homogeneous stress satisfies `div σ = 0`; the
pressure `p = T^p₂₂ / λ` frees the lateral faces, and the nominal fibre stress (force per
reference area) is `P = λ T₁₁`. -/

/-- The diagonal strain `diag(a, b, b)`. -/
def Ediag (a b : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = j then (if i = 0 then a else b) else 0

/-- `Q` of a diagonal strain `diag(a, b, b)`: `b_f a² + 2 b_t b²`. -/
theorem Q_Ediag (P : Params) (a b : ℝ) :
    Q P (Ediag a b) = P.bf * a ^ 2 + 2 * P.bt * b ^ 2 := by
  simp [Q, Ediag, Fin.sum_univ_three, coef]
  ring

/-- The Green–Lagrange strain `(Fᵀ F − I) / 2` over `ℝ`. -/
def strainR (F : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ((∑ k, F k i * F k j) - (if i = j then 1 else 0)) / 2

/-- The stretch `diag(λ, μ, μ)`. -/
def stretch (lam mu : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = j then (if i = 0 then lam else mu) else 0

/-- **The strain of the stretch** with `μ² = 1/λ`:
`diag((λ² − 1)/2, (1/λ − 1)/2, (1/λ − 1)/2)`. -/
theorem strain_stretch {lam mu : ℝ} (hmu : mu ^ 2 = 1 / lam) :
    strainR (stretch lam mu) = Ediag ((lam ^ 2 - 1) / 2) ((1 / lam - 1) / 2) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [strainR, stretch, Ediag, ← hmu] <;> ring

/-- **The stretch keeps the volume**: `det F = λ μ² = 1`. -/
theorem volume_stretch {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ^ 2 = 1 / lam) :
    lam * mu ^ 2 = 1 := by
  rw [hmu]; field_simp

/-- The total second Piola–Kirchhoff stress of the incompressible law at the uniaxial stretch:
`T = ∂W/∂E + T_a e₁e₁ᵀ − p C⁻¹`, with `C⁻¹ = diag(1/λ², λ, λ)` (`C = diag(λ², 1/λ, 1/λ)`). -/
def totalStress (P : Params) (Ta p lam : ℝ) (i j : Fin 3) : ℝ :=
  let E := Ediag ((lam ^ 2 - 1) / 2) ((1 / lam - 1) / 2)
  (P.C : ℝ) * exp (Q P E) * coef P i j * E i j + (if i = 0 ∧ j = 0 then Ta else 0) -
    p * (if i = j then (if i = 0 then 1 / lam ^ 2 else lam) else 0)

/-- The pressure that frees the lateral faces: `p = T^p₂₂ / λ`. -/
def lateralPressure (P : Params) (lam : ℝ) : ℝ :=
  (P.C : ℝ) * exp (Q P (Ediag ((lam ^ 2 - 1) / 2) ((1 / lam - 1) / 2))) * P.bt *
    ((1 / lam - 1) / 2) / lam

/-- **With that pressure the lateral faces are free and the stress is uniaxial**: every
component but `T₁₁` is zero. -/
theorem uniaxial_free (P : Params) (Ta : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (i j : Fin 3)
    (h : ¬(i = 0 ∧ j = 0)) : totalStress P Ta (lateralPressure P lam) lam i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [totalStress, lateralPressure, Ediag, coef]

/-- **The nominal fibre stress** `P = λ T₁₁ = λ C e^Q (b_f E₁₁ − b_t E₂₂ / λ³) + λ T_a`, with
`Q = b_f E₁₁² + 2 b_t E₂₂²`: the checker's `uniFactor` times `e^Q`, plus `λ T_a`. -/
theorem nominal_eq (P : Params) (Ta lam : ℚ) (hlam : lam ≠ 0) :
    (lam : ℝ) * totalStress P Ta (lateralPressure P lam) lam 0 0 =
      (uniFactor P lam : ℝ) * exp (uniQ P lam) + lam * Ta := by
  have hl : (lam : ℝ) ≠ 0 := by exact_mod_cast hlam
  have hq : Q P (Ediag (((lam : ℝ) ^ 2 - 1) / 2) ((1 / (lam : ℝ) - 1) / 2)) =
      (uniQ P lam : ℝ) := by
    rw [Q_Ediag]; simp [uniQ, uniE1, uniE2]
  simp only [totalStress, lateralPressure, hq]
  simp [Ediag, coef, uniFactor, uniE1, uniE2]
  field_simp
  ring

/-- **The checker's bounds hold the exact nominal fibre stress.** -/
theorem nominal_mem (P : Params) (Ta lam : ℚ) (hlam : lam ≠ 0) :
    (uniLo P Ta lam : ℝ) ≤ (lam : ℝ) * totalStress P Ta (lateralPressure P lam) lam 0 0 ∧
      (lam : ℝ) * totalStress P Ta (lateralPressure P lam) lam 0 0 ≤ uniHi P Ta lam := by
  rw [nominal_eq P Ta lam hlam]
  have lo := ExpBounds.expLo_le (uniQ P lam)
  have hi := ExpBounds.le_expHi (uniQ P lam)
  unfold uniLo uniHi
  simp only [ExpBounds.expLoQ_eq, ExpBounds.expHiQ_eq]
  split_ifs with ha
  · have ha' : (0 : ℝ) ≤ uniFactor P lam := by exact_mod_cast ha
    push_cast
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left lo ha', mul_le_mul_of_nonneg_left hi ha']
  · have ha' : (uniFactor P lam : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 ha))
    push_cast
    constructor <;>
      nlinarith [mul_le_mul_of_nonpos_left hi ha', mul_le_mul_of_nonpos_left lo ha']

end Englib.Guccione
