/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes.Combination.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Combining the peaks of modal responses (SRSS, CQC), with exact bounds

In a response spectrum analysis, each mode `i` gives the peak `rᵢ` of a quantity (a force, a
displacement). The peaks do not occur together, and they are combined by a rule: the square root
of the sum of squares (SRSS) `√(Σ rᵢ²)`, or the complete quadratic combination (CQC)
`√(Σᵢ Σⱼ ρᵢⱼ rᵢ rⱼ)` with the correlation `ρᵢⱼ` of modes `i` and `j`.

## Main definitions

* `ModalCombination.rho`: the correlation of two modes with the same damping ratio `ζ` and the
  ratio of frequencies `β`: `ρ = 8 ζ² (1 + β) β^{3/2} / ((1 − β²)² + 4 ζ² β (1 + β)²)`
  (E. L. Wilson, A. Der Kiureghian and E. P. Bayo, "A replacement for the SRSS method in
  seismic analysis", Earthquake Engineering and Structural Dynamics 9 (1981) 187–194,
  Eq. (14), public copy on NRC ADAMS ML060870067; the general form with unequal damping is
  Eq. (4) of U.S. NRC Regulatory Guide 1.92, Rev. 3, 2012).
* `ModalCombination.cqcSq`, `srssSq`: the squares of the combined values.
* `ModalCombination.upperSum`: a bound of `cqcSq` from bounds of each `ρᵢⱼ`.

## Main statements

* `rho_one`: a mode is fully correlated with itself; `rho_le_one`, `rho_nonneg`: `0 ≤ ρ ≤ 1`;
  `rho_inv`: `ρ` is the same for `β` and `1/β`.
* `rho_mem`: `ρ` lies between `c s₁` and `c s₂` when `s₁ ≤ √β ≤ s₂` (exact bounds).
* `cqcSq_le_upperSum`, `lowerSum_le_cqcSq`: **the combined value lies between exact bounds**.

## Implementation notes

The combination rules are rules, not theorems about the structure: that the combined value
estimates the peak of the total response is the evidence of the rule (random vibration
theory); this file proves that the numbers are what the rule says. The formula of `ρ` is a
named law, cited above; its properties proved here (`ρ(1) = 1`, `0 ≤ ρ ≤ 1`, symmetric in `β`
and `1/β`) are checks that it was copied right.

## Tags

response spectrum, modal combination, SRSS, CQC, correlation coefficient

## Summary

- Contents: combining modal peaks: SRSS, CQC with Der Kiureghian's correlation
- Results: `0 ≤ ρ ≤ 1`, `ρ(1) = 1`, symmetric in `β` and `1/β`; **exact bounds of the combined
  value** from rational bounds of each `ρ`
-/

@[expose] public section

namespace Englib

namespace ModalCombination

/-- A rational lower bound of `√β`, and an upper one (`Nat.sqrt` of `β` scaled). -/
def sqrtBounds (β : Rat) : Rat × Rat :=
  let b := β.den * sqrtScale
  let m := Nat.sqrt (β.num.toNat * β.den * sqrtScale ^ 2)
  ((m : Rat) / b, ((m + 1 : Nat) : Rat) / b)

/-- The checker's `sqrtBoundsQ` (over `ℚ`, in `Defs`) is `sqrtBounds`. -/
theorem sqrtBoundsQ_eq (β : Rat) :
    sqrtBoundsQ β = sqrtBounds β := rfl

end ModalCombination

end Englib

open Finset

namespace Englib

namespace ModalCombination

/-- The denominator of `ρ`: `(1 − β²)² + 4 ζ² β (1 + β)²`. -/
def den {K : Type} [Field K] (ζ β : K) : K := (1 - β ^ 2) ^ 2 + 4 * ζ ^ 2 * β * (1 + β) ^ 2

/-- The factor of `√β` in `ρ`: `8 ζ² (1 + β) β / den`. -/
def coef {K : Type} [Field K] (ζ β : K) : K := 8 * ζ ^ 2 * (1 + β) * β / den ζ β

/-- The checker's `denQ` (over `ℚ`, in `Defs`, written by hand) is `den`. -/
theorem denQ_eq (ζ β : ℚ) : denQ ζ β = den ζ β := rfl

/-- The checker's `coefQ` (over `ℚ`, in `Defs`, written by hand) is `coef`. -/
theorem coefQ_eq (ζ β : ℚ) : coefQ ζ β = coef ζ β := rfl

noncomputable section

/-- The correlation of two modes with damping ratio `ζ` and ratio of frequencies `β`:
`8 ζ² (1 + β) β^{3/2} / ((1 − β²)² + 4 ζ² β (1 + β)²)`. -/
def rho (ζ β : ℝ) : ℝ := coef ζ β * √β

/-- The denominator is positive. -/
theorem den_pos {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) : 0 < den ζ β := by
  unfold den; positivity

/-- **A mode is fully correlated with itself.** -/
theorem rho_one {ζ : ℝ} (hζ : 0 < ζ) : rho ζ 1 = 1 := by
  unfold rho coef den
  rw [Real.sqrt_one]
  field_simp
  ring

/-- `ρ ≥ 0`. -/
theorem rho_nonneg {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) : 0 ≤ rho ζ β := by
  unfold rho coef
  have := den_pos hζ hβ
  positivity

/-- **`ρ ≤ 1`**: `4ζ²β(1+β)² − 8ζ²(1+β)β^{3/2} = 4ζ²β(1+β)(1 − √β)² ≥ 0`. -/
theorem rho_le_one {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) : rho ζ β ≤ 1 := by
  have hd := den_pos hζ hβ
  have hs := Real.sq_sqrt hβ.le
  have key : den ζ β - 8 * ζ ^ 2 * (1 + β) * β * √β =
      (1 - β ^ 2) ^ 2 + 4 * ζ ^ 2 * β * (1 + β) * (1 - √β) ^ 2 := by
    unfold den
    rw [show (1 - √β) ^ 2 = 1 - 2 * √β + √β ^ 2 by ring, hs]
    ring
  have hk : 0 ≤ (1 - β ^ 2) ^ 2 + 4 * ζ ^ 2 * β * (1 + β) * (1 - √β) ^ 2 := by positivity
  unfold rho coef
  rw [div_mul_eq_mul_div, div_le_one hd]
  linarith

/-- **`ρ` is the same for `β` and `1/β`** (the order of the two modes does not matter). -/
theorem rho_inv {ζ β : ℝ} (hβ : 0 < β) : rho ζ β⁻¹ = rho ζ β := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ β = s ^ 2 :=
    ⟨√β, Real.sqrt_pos.mpr hβ, (Real.sq_sqrt hβ.le).symm⟩
  have h1 : √((s ^ 2)⁻¹) = s⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hs0.le]
  have h2 : √(s ^ 2) = s := Real.sqrt_sq hs0.le
  unfold rho coef den
  rw [h1, h2]
  field_simp
  ring

/-- **Exact bounds of `ρ`**: from `s₁ ≤ √β ≤ s₂`. -/
theorem rho_mem {ζ β s₁ s₂ : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (h1 : s₁ ≤ √β) (h2 : √β ≤ s₂) :
    coef ζ β * s₁ ≤ rho ζ β ∧ rho ζ β ≤ coef ζ β * s₂ := by
  have hc : 0 ≤ coef ζ β := by unfold coef; have := den_pos hζ hβ; positivity
  exact ⟨mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc⟩

/-- The square of the CQC combination of the peaks `r` of modes with frequencies `ω`. -/
def cqcSq {n : ℕ} (ζ : ℝ) (ω r : Fin n → ℝ) : ℝ := ∑ i, ∑ j, rho ζ (ω j / ω i) * r i * r j

/-- The square of the SRSS combination. -/
def srssSq {n : ℕ} (r : Fin n → ℝ) : ℝ := ∑ i, r i ^ 2

/-- `coef` is not negative. -/
theorem coef_nonneg {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) : 0 ≤ coef ζ β := by
  unfold coef; have := den_pos hζ hβ; positivity

end

/-- `coef`, from exact to real numbers. -/
theorem cast_coef (ζ β : ℚ) : ((coef ζ β : ℚ) : ℝ) = coef (ζ : ℝ) (β : ℝ) := by
  simp [coef, den]

/-- Core Lean's `Rat.floor` is `⌊·⌋`. -/
theorem _root_.Rat.floor_eq_intFloor (q : ℚ) : q.floor = ⌊q⌋ := rfl

/-- Core Lean's `-⌊-q⌋` is `⌈q⌉`. -/
theorem _root_.Rat.neg_floor_neg_eq_intCeil (q : ℚ) : -(-q).floor = ⌈q⌉ := rfl

/-- A lower bound of `ρ ζ β`: `coef · s₁` rounded down, when `s₁ ≤ √β` is checked, else `0`. -/
def rhoLo (ζ β : ℚ) : ℚ :=
  let s := (sqrtBounds β).1
  if 0 ≤ s ∧ s ^ 2 ≤ β then max 0 ((⌊coef ζ β * s * rhoDenominator⌋ : ℚ) / rhoDenominator)
  else 0

/-- `coef · s` rounded down when `s` is a checked lower bound of `√β`, else `0`. -/
def rhoLoOf (c s β : ℚ) : ℚ :=
  if 0 ≤ s ∧ s ^ 2 ≤ β then max 0 ((⌊c * s * rhoDenominator⌋ : ℚ) / rhoDenominator) else 0

/-- The checker's `rhoLoOfQ` (over `ℚ`, in `Defs`, written by hand) is `rhoLoOf`. -/
theorem rhoLoOfQ_eq (c s β : ℚ) : rhoLoOfQ c s β = rhoLoOf c s β := rfl

/-- The checker's `rhoLoQ` (over `ℚ`, in `Defs`, written by hand) is `rhoLo`. -/
theorem rhoLoQ_eq (ζ β : ℚ) : rhoLoQ ζ β = rhoLo ζ β := by
  rw [rhoLoQ, rhoLoOfQ_eq, sqrtBoundsQ_eq, coefQ_eq]
  rfl

/-- An upper bound of `ρ ζ β`: `coef · s₂` rounded up, when `√β ≤ s₂` is checked, else `1`. -/
def rhoHi (ζ β : ℚ) : ℚ :=
  let s := (sqrtBounds β).2
  if 0 ≤ s ∧ β ≤ s ^ 2 then min 1 ((⌈coef ζ β * s * rhoDenominator⌉ : ℚ) / rhoDenominator)
  else 1

/-- `coef · s` rounded up when `s` is a checked upper bound of `√β`, else `1`. -/
def rhoHiOf (c s β : ℚ) : ℚ :=
  if 0 ≤ s ∧ β ≤ s ^ 2 then min 1 ((⌈c * s * rhoDenominator⌉ : ℚ) / rhoDenominator) else 1

/-- The checker's `rhoHiOfQ` (over `ℚ`, in `Defs`, written by hand) is `rhoHiOf`. -/
theorem rhoHiOfQ_eq (c s β : ℚ) : rhoHiOfQ c s β = rhoHiOf c s β := rfl

/-- The checker's `rhoHiQ` (over `ℚ`, in `Defs`, written by hand) is `rhoHi`. -/
theorem rhoHiQ_eq (ζ β : ℚ) : rhoHiQ ζ β = rhoHi ζ β := by
  rw [rhoHiQ, rhoHiOfQ_eq, sqrtBoundsQ_eq, coefQ_eq]
  rfl

/-- **`rhoLo` and `rhoHi` bound `ρ`** (exact numbers, real `ρ`). -/
theorem rhoLo_le_rho {ζ β : ℚ} (hζ : 0 < ζ) (hβ : 0 < β) :
    ((rhoLo ζ β : ℚ) : ℝ) ≤ rho ζ β := by
  have hζ' : (0 : ℝ) < ζ := by exact_mod_cast hζ
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  unfold rhoLo; dsimp only
  split_ifs with h
  · rw [Rat.cast_max, Rat.cast_zero]
    refine max_le (rho_nonneg hζ' hβ') ?_
    have hD : (0 : ℚ) < rhoDenominator := by unfold rhoDenominator; positivity
    have h1 : (⌊coef ζ β * (sqrtBounds β).1 * rhoDenominator⌋ : ℚ) / rhoDenominator ≤
        coef ζ β * (sqrtBounds β).1 := by
      rw [div_le_iff₀ hD]; exact Int.floor_le _
    have hs : (((sqrtBounds β).1 : ℚ) : ℝ) ≤ √(β : ℝ) := by
      rw [← Real.sqrt_sq (by exact_mod_cast h.1 : (0 : ℝ) ≤ ((sqrtBounds β).1 : ℚ))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast h.2)
    calc (((⌊coef ζ β * (sqrtBounds β).1 * rhoDenominator⌋ : ℚ) / rhoDenominator : ℚ) : ℝ)
        ≤ ((coef ζ β * (sqrtBounds β).1 : ℚ) : ℝ) := by exact_mod_cast h1
      _ = coef (ζ : ℝ) β * (((sqrtBounds β).1 : ℚ) : ℝ) := by rw [Rat.cast_mul, cast_coef]
      _ ≤ rho ζ β := (rho_mem hζ' hβ' hs le_rfl).1
  · simpa using rho_nonneg hζ' hβ'

/-- **`rhoHi` bounds `ρ` from above.** -/
theorem rho_le_rhoHi {ζ β : ℚ} (hζ : 0 < ζ) (hβ : 0 < β) :
    rho ζ β ≤ ((rhoHi ζ β : ℚ) : ℝ) := by
  have hζ' : (0 : ℝ) < ζ := by exact_mod_cast hζ
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  unfold rhoHi; dsimp only
  split_ifs with h
  · rw [Rat.cast_min, Rat.cast_one]
    refine le_min (rho_le_one hζ' hβ') ?_
    have hD : (0 : ℚ) < rhoDenominator := by unfold rhoDenominator; positivity
    have h1 : coef ζ β * (sqrtBounds β).2 ≤
        (⌈coef ζ β * (sqrtBounds β).2 * rhoDenominator⌉ : ℚ) / rhoDenominator := by
      rw [le_div_iff₀ hD]; exact Int.le_ceil _
    have hs : √(β : ℝ) ≤ (((sqrtBounds β).2 : ℚ) : ℝ) := by
      rw [← Real.sqrt_sq (by exact_mod_cast h.1 : (0 : ℝ) ≤ ((sqrtBounds β).2 : ℚ))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast h.2)
    calc rho ζ β ≤ coef (ζ : ℝ) β * (((sqrtBounds β).2 : ℚ) : ℝ) :=
          (rho_mem hζ' hβ' le_rfl hs).2
      _ = ((coef ζ β * (sqrtBounds β).2 : ℚ) : ℝ) := by rw [Rat.cast_mul, cast_coef]
      _ ≤ _ := by exact_mod_cast h1
  · simpa using rho_le_one hζ' hβ'

/-- An upper bound of `Σ ρᵢⱼ rᵢ rⱼ` from bounds `lo ≤ ρᵢⱼ ≤ hi`: the upper bound of each `ρ`
where `rᵢ rⱼ ≥ 0`, the lower one elsewhere. -/
def upperSum {K : Type} [Field K] [LinearOrder K] {n : ℕ} (lo hi : Fin n → Fin n → K)
    (r : Fin n → K) : K :=
  ∑ i, ∑ j, (if 0 ≤ r i * r j then hi i j else lo i j) * (r i * r j)

/-- A lower bound of `Σ ρᵢⱼ rᵢ rⱼ` from bounds `lo ≤ ρᵢⱼ ≤ hi`. -/
def lowerSum {K : Type} [Field K] [LinearOrder K] {n : ℕ} (lo hi : Fin n → Fin n → K)
    (r : Fin n → K) : K :=
  ∑ i, ∑ j, (if 0 ≤ r i * r j then lo i j else hi i j) * (r i * r j)

/-- The checker's `upperSumQ` (over `ℚ`, in `Defs`, written by hand) is `upperSum`. -/
theorem upperSumQ_eq {n : ℕ} (lo hi : Fin n → Fin n → ℚ) (r : Fin n → ℚ) :
    upperSumQ lo hi r = upperSum lo hi r := by
  simp only [upperSumQ, upperSum, Fin.sum_ofFn]

/-- The checker's `lowerSumQ` (over `ℚ`, in `Defs`, written by hand) is `lowerSum`. -/
theorem lowerSumQ_eq {n : ℕ} (lo hi : Fin n → Fin n → ℚ) (r : Fin n → ℚ) :
    lowerSumQ lo hi r = lowerSum lo hi r := by
  simp only [lowerSumQ, lowerSum, Fin.sum_ofFn]

/-- **The CQC square is at most the upper sum.** -/
theorem cqcSq_le_upperSum {n : ℕ} {ζ : ℝ} {ω r : Fin n → ℝ} {lo hi : Fin n → Fin n → ℝ}
    (h : ∀ i j, lo i j ≤ rho ζ (ω j / ω i) ∧ rho ζ (ω j / ω i) ≤ hi i j) :
    cqcSq ζ ω r ≤ upperSum lo hi r := by
  unfold cqcSq upperSum
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  split_ifs with hr
  · exact mul_le_mul_of_nonneg_right (h i j).2 hr
  · exact mul_le_mul_of_nonpos_right (h i j).1 (le_of_lt (not_le.mp hr))

/-- **The CQC square is at least the lower sum.** -/
theorem lowerSum_le_cqcSq {n : ℕ} {ζ : ℝ} {ω r : Fin n → ℝ} {lo hi : Fin n → Fin n → ℝ}
    (h : ∀ i j, lo i j ≤ rho ζ (ω j / ω i) ∧ rho ζ (ω j / ω i) ≤ hi i j) :
    lowerSum lo hi r ≤ cqcSq ζ ω r := by
  unfold cqcSq lowerSum
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  split_ifs with hr
  · exact mul_le_mul_of_nonneg_right (h i j).1 hr
  · exact mul_le_mul_of_nonpos_right (h i j).2 (le_of_lt (not_le.mp hr))

/-- The checked bounds of every `ρᵢⱼ`, for exact frequencies `ω`. -/
def loQ {n : ℕ} (ζ : ℚ) (ω : Fin n → ℚ) (i j : Fin n) : ℚ := rhoLo ζ (ω j / ω i)

/-- The checked upper bounds of every `ρᵢⱼ`. -/
def hiQ {n : ℕ} (ζ : ℚ) (ω : Fin n → ℚ) (i j : Fin n) : ℚ := rhoHi ζ (ω j / ω i)

/-- The checker's `loBound` (in `Defs`) is `loQ`. -/
theorem loBound_eq {n : ℕ} (ζ : ℚ) (ω : Fin n → ℚ) : loBound ζ ω = loQ ζ ω := by
  funext i j
  exact rhoLoQ_eq ζ (ω j / ω i)

/-- The checker's `hiBound` (in `Defs`) is `hiQ`. -/
theorem hiBound_eq {n : ℕ} (ζ : ℚ) (ω : Fin n → ℚ) : hiBound ζ ω = hiQ ζ ω := by
  funext i j
  exact rhoHiQ_eq ζ (ω j / ω i)

/-- The upper and lower sums, from exact to real numbers. -/
theorem cast_upperSum {n : ℕ} (lo hi : Fin n → Fin n → ℚ) (r : Fin n → ℚ) :
    ((upperSum lo hi r : ℚ) : ℝ) =
      upperSum (fun i j => (lo i j : ℝ)) (fun i j => (hi i j : ℝ)) (fun i => (r i : ℝ)) := by
  simp only [upperSum, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ)]
  congr! 4 with i _ j _
  simp only [← Rat.cast_mul, Rat.cast_nonneg]

/-- The lower sum, from exact to real numbers. -/
theorem cast_lowerSum {n : ℕ} (lo hi : Fin n → Fin n → ℚ) (r : Fin n → ℚ) :
    ((lowerSum lo hi r : ℚ) : ℝ) =
      lowerSum (fun i j => (lo i j : ℝ)) (fun i j => (hi i j : ℝ)) (fun i => (r i : ℝ)) := by
  simp only [lowerSum, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ)]
  congr! 4 with i _ j _
  simp only [← Rat.cast_mul, Rat.cast_nonneg]

/-- The checked bounds hold for every pair of modes. -/
theorem bounds_hold {n : ℕ} {ζ : ℚ} {ω : Fin n → ℚ} (hζ : 0 < ζ) (hω : ∀ i, 0 < ω i)
    (i j : Fin n) :
    ((loQ ζ ω i j : ℚ) : ℝ) ≤ rho ζ ((ω j : ℝ) / ω i) ∧
      rho ζ ((ω j : ℝ) / ω i) ≤ ((hiQ ζ ω i j : ℚ) : ℝ) := by
  have hβ : 0 < ω j / ω i := div_pos (hω j) (hω i)
  have e : ((ω j : ℝ) / ω i) = ((ω j / ω i : ℚ) : ℝ) := by push_cast; rfl
  rw [e]
  exact ⟨rhoLo_le_rho hζ hβ, rho_le_rhoHi hζ hβ⟩

/-- **The CQC value is at most `U`** when `0 ≤ U` and the exact upper sum is at most `U²`. -/
theorem sqrt_cqcSq_le {n : ℕ} {ζ : ℚ} {ω r : Fin n → ℚ} {U : ℚ} (hζ : 0 < ζ)
    (hω : ∀ i, 0 < ω i) (hU : 0 ≤ U) (h : upperSum (loQ ζ ω) (hiQ ζ ω) r ≤ U ^ 2) :
    √(cqcSq (ζ : ℝ) (fun i => (ω i : ℝ)) (fun i => (r i : ℝ))) ≤ U := by
  have h1 := cqcSq_le_upperSum (r := fun i => (r i : ℝ)) (bounds_hold hζ hω)
  rw [← cast_upperSum] at h1
  have h2 : ((upperSum (loQ ζ ω) (hiQ ζ ω) r : ℚ) : ℝ) ≤ (U : ℝ) ^ 2 := by exact_mod_cast h
  calc √(cqcSq (ζ : ℝ) (fun i => (ω i : ℝ)) (fun i => (r i : ℝ))) ≤ √((U : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (h1.trans h2)
    _ = U := Real.sqrt_sq (by exact_mod_cast hU)

/-- **The CQC value is at least `L`** when `L ≤ 0`, or the exact lower sum is at least `L²`. -/
theorem le_sqrt_cqcSq {n : ℕ} {ζ : ℚ} {ω r : Fin n → ℚ} {L : ℚ} (hζ : 0 < ζ)
    (hω : ∀ i, 0 < ω i) (h : L ≤ 0 ∨ L ^ 2 ≤ lowerSum (loQ ζ ω) (hiQ ζ ω) r) :
    (L : ℝ) ≤ √(cqcSq (ζ : ℝ) (fun i => (ω i : ℝ)) (fun i => (r i : ℝ))) := by
  rcases h with h | h
  · exact (by exact_mod_cast h : (L : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)
  · rcases le_or_gt L 0 with hL | hL
    · exact (by exact_mod_cast hL : (L : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)
    have h1 := lowerSum_le_cqcSq (r := fun i => (r i : ℝ)) (bounds_hold hζ hω)
    rw [← cast_lowerSum] at h1
    have h2 : (L : ℝ) ^ 2 ≤ ((lowerSum (loQ ζ ω) (hiQ ζ ω) r : ℚ) : ℝ) := by exact_mod_cast h
    calc (L : ℝ) = √((L : ℝ) ^ 2) := (Real.sqrt_sq (by exact_mod_cast hL.le)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (h2.trans h1)

/-- **The SRSS value is at most `U`** when `0 ≤ U` and `Σ rᵢ² ≤ U²`. -/
theorem sqrt_srssSq_le {n : ℕ} {r : Fin n → ℚ} {U : ℚ} (hU : 0 ≤ U)
    (h : (∑ i, r i ^ 2) ≤ U ^ 2) : √(srssSq fun i => (r i : ℝ)) ≤ U := by
  have h2 : srssSq (fun i => (r i : ℝ)) ≤ (U : ℝ) ^ 2 := by
    unfold srssSq; push_cast [← Rat.cast_pow, ← Rat.cast_sum]; exact_mod_cast h
  calc √(srssSq fun i => (r i : ℝ)) ≤ √((U : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
    _ = U := Real.sqrt_sq (by exact_mod_cast hU)

/-- **The SRSS value is at least `L`** when `L ≤ 0` or `L² ≤ Σ rᵢ²`. -/
theorem le_sqrt_srssSq {n : ℕ} {r : Fin n → ℚ} {L : ℚ}
    (h : L ≤ 0 ∨ L ^ 2 ≤ ∑ i, r i ^ 2) : (L : ℝ) ≤ √(srssSq fun i => (r i : ℝ)) := by
  rcases le_or_gt L 0 with hL | hL
  · exact (by exact_mod_cast hL : (L : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)
  have h' : L ^ 2 ≤ ∑ i, r i ^ 2 := h.resolve_left (not_le.mpr hL)
  have h2 : (L : ℝ) ^ 2 ≤ srssSq fun i => (r i : ℝ) := by
    unfold srssSq; push_cast [← Rat.cast_pow, ← Rat.cast_sum]; exact_mod_cast h'
  calc (L : ℝ) = √((L : ℝ) ^ 2) := (Real.sqrt_sq (by exact_mod_cast hL.le)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h2

end ModalCombination

end Englib
