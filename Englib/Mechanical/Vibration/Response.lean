/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Vibration.Response.Defs
public import Englib.Mechanical.Vibration.Forced
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Response over a whole band of frequencies

A machine `M ẍ + C ẋ + K x = f(t)` is shaken at the circular frequency `ω`. After a while it moves
at that frequency only: `x(t) = Re (z e^{iωt})`, where the complex vector `z` solves
`(K + iωC − ω²M) z = F(ω)`. The usual way to show that vibrations stay small is to compute `z` at
many frequencies and to plot the amplitudes. A narrow peak between two of these frequencies is then
missed. This module proves limits **for every frequency of a band**, and for every value of
uncertain stiffnesses, dampings and masses in given ranges.

The band (and the ranges) are cut into boxes. In the middle `ω₀` of a box the search gives an
approximate inverse `Y` of `K + iωC − ω²M` and, for each load, the response as a cubic polynomial in
`ω − ω₀`. Two bounds make this a proof:

* if `|I − Y D(ω)| w ≤ q w` row by row, with `q < 1` and positive sizes `w`, then `D(ω)` has an
  inverse, so there is exactly one steady motion;
* if also `|Y (F − D(ω) z̃)| ≤ ρ w`, then the true `z` is within `ρ w / (1 − q)` of `z̃`.

The amplitude of an output is then at most the largest modulus of a cubic curve in the complex plane
(bounded by its four Bézier control points) plus this small error.

The search uses whole numbers in units of its own (`Response.Leaf`): the check then needs no
reduction of fractions, and the theorems turn the units back.

## Main definitions

* `Response.System`, `Response.System.at`: the machine, and its matrices for given uncertain values.
* `Response.Moves`: the equation of motion under a harmonic load.
* `Response.steady`: the motion `Re (z e^{iωt})`.
* `Response.Load.force`, `Response.Output.value`: a load and an output as functions of time.

## Main statements

* `Response.solve_bound`: an approximate inverse and an approximate solution of a linear system over
  `ℂ` give a unique solution and its distance.
* `Response.Covered.good`: **for every frequency of the band and every value of the uncertain parts,
  each load has exactly one steady motion, and every output stays within its limit at all times**.
* `Response.Moves.energy_sub`: any other motion under the same load differs from the steady one by a
  free vibration whose energy never grows, when the damping takes energy out.

## Implementation notes

Linear model, viscous damping, one frequency at a time, each load acting alone. The start of the
motion (the transient) is covered only through `Moves.energy_sub`.

## Tags

vibration, frequency response, resonance, harmonic response, peak, band, transmissibility

## Summary

- Contents: harmonic response over a whole band of frequencies, with uncertain values
- Results: **amplitudes within limits for every frequency of a band**, not at samples only; the
  steady motion exists and is unique

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

open Matrix Complex

namespace Englib

namespace Response

/-! ### Complex whole numbers and polynomials -/

namespace CZ

/-- The complex number. -/
noncomputable def toC (a : CZ) : ℂ := ⟨(a.re : ℝ), (a.im : ℝ)⟩

@[simp] lemma toC_zero : zero.toC = 0 := by
  apply Complex.ext <;> simp [toC, zero]

@[simp] lemma toC_add (a b : CZ) : (a.add b).toC = a.toC + b.toC := by
  apply Complex.ext <;> simp [toC, add]

@[simp] lemma toC_neg (a : CZ) : a.neg.toC = -a.toC := by
  apply Complex.ext <;> simp [toC, neg]

@[simp] lemma toC_mul (a b : CZ) : (a.mul b).toC = a.toC * b.toC := by
  apply Complex.ext <;> simp [toC, mul]

@[simp] lemma toC_smul (c : ℤ) (a : CZ) : (a.smul c).toC = (c : ℂ) * a.toC := by
  apply Complex.ext <;> simp [toC, smul]

lemma toC_real (c : ℤ) : (⟨c, 0⟩ : CZ).toC = (c : ℂ) := by
  apply Complex.ext <;> simp [toC]

lemma normSq_toC (a : CZ) : Complex.normSq a.toC = ((a.nsq : ℤ) : ℝ) := by
  simp [toC, nsq, Complex.normSq_apply]

/-- `mag2` is at or above twice the modulus. -/
lemma norm_le_mag2 (a : CZ) : 2 * ‖a.toC‖ ≤ ((a.mag2 : ℤ) : ℝ) := by
  have hx := abs_nonneg (a.re : ℝ)
  have hy := abs_nonneg (a.im : ℝ)
  have hn : ∀ m : ℤ, ((m.natAbs : ℤ) : ℝ) = |(m : ℝ)| := fun m => by
    rw [Int.natCast_natAbs, Int.cast_abs]
  have e : ((a.mag2 : ℤ) : ℝ) =
      2 * (max |(a.re : ℝ)| |(a.im : ℝ)| + min |(a.re : ℝ)| |(a.im : ℝ)| / 2) := by
    rw [mag2, Int.cast_add, Int.cast_mul, Int.cast_max, Int.cast_min, hn, hn]
    push_cast
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Complex.norm_def]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Complex.normSq_apply]
  simp only [toC]
  rw [← abs_mul_abs_self (a.re : ℝ), ← abs_mul_abs_self (a.im : ℝ)]
  rcases le_total |(a.re : ℝ)| |(a.im : ℝ)| with h | h
  · rw [max_eq_right h, min_eq_left h]
    nlinarith [mul_nonneg hx (sub_nonneg.2 h)]
  · rw [max_eq_left h, min_eq_right h]
    nlinarith [mul_nonneg hy (sub_nonneg.2 h)]

end CZ

/-- The value of a polynomial at `δ`. -/
noncomputable def evalP (δ : ℝ) : CPoly → ℂ
  | [] => 0
  | a :: p => a.toC + δ * evalP δ p

lemma evalP_addP (δ : ℝ) : ∀ p q : CPoly, evalP δ (addP p q) = evalP δ p + evalP δ q
  | [], q => by simp [addP, evalP]
  | a :: p, [] => by simp [addP, evalP]
  | a :: p, b :: q => by
    simp only [addP, evalP, CZ.toC_add, evalP_addP δ p q]
    ring

lemma evalP_negP (δ : ℝ) : ∀ p : CPoly, evalP δ (negP p) = -evalP δ p
  | [] => by simp [negP, evalP]
  | a :: p => by
    have := evalP_negP δ p
    simp only [negP] at this
    simp only [negP, List.map_cons, evalP, CZ.toC_neg, this]
    ring

lemma evalP_map_mul (δ : ℝ) (a : CZ) : ∀ p : CPoly, evalP δ (p.map a.mul) = a.toC * evalP δ p
  | [] => by simp [evalP]
  | b :: p => by
    simp only [List.map_cons, evalP, CZ.toC_mul, evalP_map_mul δ a p]
    ring

lemma evalP_mulP (δ : ℝ) : ∀ p q : CPoly, evalP δ (mulP p q) = evalP δ p * evalP δ q
  | [], q => by simp [mulP, evalP]
  | a :: p, q => by
    simp only [mulP, evalP_addP, evalP_map_mul, evalP, CZ.toC_zero, evalP_mulP δ p q]
    ring

lemma evalP_sumP {n : ℕ} (δ : ℝ) (f : Fin n → CPoly) :
    evalP δ (sumP f) = ∑ j, evalP δ (f j) := by
  have h : ∀ l : List (Fin n),
      evalP δ (l.foldr (fun j acc => addP (f j) acc) []) = (l.map fun j => evalP δ (f j)).sum := by
    intro l
    induction l with
    | nil => simp [evalP]
    | cons j l ih => simp only [List.foldr_cons, evalP_addP, ih, List.map_cons, List.sum_cons]
  rw [sumP, h, Fin.sum_univ_def]

/-- `bnd2 h p` bounds twice the modulus of `p` wherever `|δ| ≤ h`. -/
lemma norm_evalP_le {h : ℤ} {δ : ℝ} (hδ : |δ| ≤ h) :
    ∀ p : CPoly, 2 * ‖evalP δ p‖ ≤ ((bnd2 h p : ℤ) : ℝ)
  | [] => by simp [evalP, bnd2]
  | a :: p => by
    have ih := norm_evalP_le hδ p
    have h0 : (0 : ℝ) ≤ h := (abs_nonneg δ).trans hδ
    calc 2 * ‖evalP δ (a :: p)‖ ≤ 2 * (‖a.toC‖ + ‖(δ : ℂ) * evalP δ p‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
      _ = 2 * ‖a.toC‖ + |δ| * (2 * ‖evalP δ p‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ a.mag2 + h * bnd2 h p :=
        add_le_add a.norm_le_mag2 (mul_le_mul hδ ih (by positivity) h0)
      _ = ((bnd2 h (a :: p) : ℤ) : ℝ) := by simp [bnd2]

lemma evalP_quadPoly (ω₀ : ℤ) (δ : ℝ) (k c m : CZ) :
    evalP δ (quadPoly ω₀ k c m) =
      k.toC + I * ((ω₀ + δ : ℝ) : ℂ) * c.toC - ((ω₀ + δ : ℝ) : ℂ) ^ 2 * m.toC := by
  apply Complex.ext <;> simp [quadPoly, evalP, CZ.toC, pow_two] <;> ring

lemma evalP_realPoly (ω₀ k c m : ℤ) (δ : ℝ) :
    evalP δ (realPoly ω₀ k c m) =
      (k : ℂ) + I * ((ω₀ + δ : ℝ) : ℂ) * (c : ℂ) - ((ω₀ + δ : ℝ) : ℂ) ^ 2 * (m : ℂ) := by
  unfold realPoly
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [evalP]
  · rw [evalP_quadPoly, CZ.toC_real, CZ.toC_real, CZ.toC_real]

/-- The norm from the square of the modulus. -/
lemma norm_le_of_nsq {z : CZ} {r : ℚ} (h0 : 0 ≤ r) (h : (z.nsq : ℚ) ≤ r * r) : ‖z.toC‖ ≤ r := by
  rw [Complex.norm_def, CZ.normSq_toC]
  refine Real.sqrt_le_iff.2 ⟨by exact_mod_cast h0, ?_⟩
  rw [pow_two]
  exact_mod_cast h

/-- A cubic curve lies in the convex hull of its control points: if these have modulus at most `r`,
so has the curve for every `s` in `[−1, 1]`. -/
lemma cubic_le {a b c d : ℂ} {r s : ℝ} (hs : |s| ≤ 1)
    (h0 : ‖a + c - (b + d)‖ ≤ r) (h1 : ‖a - c / 3 + (-b / 3 + d)‖ ≤ r)
    (h2 : ‖a - c / 3 + (b / 3 - d)‖ ≤ r) (h3 : ‖a + c + (b + d)‖ ≤ r) :
    ‖a + s * b + s ^ 2 * c + s ^ 3 * d‖ ≤ r := by
  obtain ⟨hl, hu⟩ := abs_le.1 hs
  have e : a + s * b + s ^ 2 * c + s ^ 3 * d =
      (((1 - s) ^ 3 / 8 : ℝ) : ℂ) * (a + c - (b + d)) +
      ((3 * (1 - s) ^ 2 * (1 + s) / 8 : ℝ) : ℂ) * (a - c / 3 + (-b / 3 + d)) +
      ((3 * (1 - s) * (1 + s) ^ 2 / 8 : ℝ) : ℂ) * (a - c / 3 + (b / 3 - d)) +
      (((1 + s) ^ 3 / 8 : ℝ) : ℂ) * (a + c + (b + d)) := by
    push_cast
    ring
  have p : 0 ≤ 1 - s := by linarith
  have m : 0 ≤ 1 + s := by linarith
  have t : ∀ (x : ℝ) (z : ℂ), 0 ≤ x → ‖z‖ ≤ r → ‖(x : ℂ) * z‖ ≤ x * r := by
    intro x z hx hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left hz hx
  rw [e]
  have b0 := t _ _ (by positivity : 0 ≤ (1 - s) ^ 3 / 8) h0
  have b1 := t _ _ (by positivity : 0 ≤ 3 * (1 - s) ^ 2 * (1 + s) / 8) h1
  have b2 := t _ _ (by positivity : 0 ≤ 3 * (1 - s) * (1 + s) ^ 2 / 8) h2
  have b3 := t _ _ (by positivity : 0 ≤ (1 + s) ^ 3 / 8) h3
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add b0 b1)) b2)) b3)).trans (le_of_eq ?_)
  ring

/-- The first four terms and the rest. -/
lemma evalP_split (δ : ℝ) (p : CPoly) :
    evalP δ p = (p.getD 0 .zero).toC + δ * (p.getD 1 .zero).toC + δ ^ 2 * (p.getD 2 .zero).toC +
      δ ^ 3 * (p.getD 3 .zero).toC + δ ^ 4 * evalP δ (p.drop 4) := by
  match p with
  | [] => simp [evalP]
  | [a] => simp [evalP]
  | [a, b] => simp [evalP]
  | [a, b, c] => simp [evalP]; ring
  | a :: b :: c :: d :: r => simp [evalP]; ring

/-- What `hullOk` checks: the modulus is at most `L` wherever `|δ| ≤ h`. -/
theorem hullOk_spec {h : ℤ} {L : ℚ} {p : CPoly} (hc : hullOk h p L = true) {δ : ℝ}
    (hδ : |δ| ≤ h) : ‖evalP δ p‖ ≤ L := by
  have h0 : (0 : ℝ) ≤ h := (abs_nonneg δ).trans hδ
  simp only [hullOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr, c0⟩, c1⟩, c2⟩, c3⟩ := hc
  have n0 := norm_le_of_nsq hr c0
  have n1 := norm_le_of_nsq hr c1
  have n2 := norm_le_of_nsq hr c2
  have n3 := norm_le_of_nsq hr c3
  simp only [CZ.toC_add, CZ.toC_neg, CZ.toC_smul] at n0 n1 n2 n3
  push_cast at n0 n1 n2 n3
  -- `δ = s h` with `|s| ≤ 1`.
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, |s| ≤ 1 ∧ δ = s * h := by
    rcases h0.eq_or_lt with h1 | h1
    · refine ⟨0, by simp, ?_⟩
      rw [← h1] at hδ
      simpa using abs_nonpos_iff.1 hδ
    · refine ⟨δ / h, ?_, by field_simp⟩
      rw [abs_div, abs_of_pos h1, div_le_one h1]
      exact hδ
  have tail : ‖(δ : ℂ) ^ 4 * evalP δ (p.drop 4)‖ ≤ h * h * h * h * bnd2 h (p.drop 4) / 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_evalP_le hδ (p.drop 4)
    have h2 : ‖evalP δ (p.drop 4)‖ ≤ (bnd2 h (p.drop 4) : ℝ) / 2 := by linarith
    calc |δ| ^ 4 * ‖evalP δ (p.drop 4)‖ ≤ (h : ℝ) ^ 4 * (bnd2 h (p.drop 4) / 2) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hδ 4) h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  set r : ℝ := L - h * h * h * h * bnd2 h (p.drop 4) / 2 with hrd
  have third : ∀ {u v : ℂ}, v = 3 * u →
      ‖v‖ ≤ 3 * (L : ℝ) - 3 * (h * h * h * h * bnd2 h (p.drop 4)) / 2 → ‖u‖ ≤ r := by
    intro u v huv hv
    rw [huv, norm_mul] at hv
    have : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [this] at hv
    rw [hrd]
    linarith
  have cub := cubic_le (a := (p.getD 0 .zero).toC) (b := h * (p.getD 1 .zero).toC)
    (c := h * h * (p.getD 2 .zero).toC) (d := h * h * h * (p.getD 3 .zero).toC) hs
    (third (by ring) n0) (third (by ring) n1) (third (by ring) n2) (third (by ring) n3)
  have e : evalP δ p = ((p.getD 0 .zero).toC + s * (h * (p.getD 1 .zero).toC) +
      s ^ 2 * (h * h * (p.getD 2 .zero).toC) + s ^ 3 * (h * h * h * (p.getD 3 .zero).toC)) +
      (δ : ℂ) ^ 4 * evalP δ (p.drop 4) := by
    rw [evalP_split δ p, hsd]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add cub tail).trans (le_of_eq ?_))
  rw [hrd]
  ring

/-! ### Linear systems over the complex numbers -/

/-- **An approximate inverse and an approximate solution are enough.** If `|I − Y D| w ≤ q w` row by
row with `q < 1` and `w > 0`, then `D z = F` has exactly one solution; and if the approximate
solution `z̃` has `|Y (F − D z̃)| ≤ ρ w`, the solution is within `ρ w / (1 − q)` of it. -/
theorem solve_bound {n : ℕ} {D Y : Matrix (Fin n) (Fin n) ℂ} {w : Fin n → ℝ} {q : ℝ}
    (hw : ∀ i, 0 < w i) (hq : q < 1) (h : ∀ i, ∑ j, ‖(1 - Y * D) i j‖ * w j ≤ q * w i)
    (F : Fin n → ℂ) :
    ∃ z, D *ᵥ z = F ∧ (∀ z', D *ᵥ z' = F → z' = z) ∧ ∀ (zt : Fin n → ℂ) (ρ : ℝ),
      (∀ i, ‖(Y *ᵥ (F - D *ᵥ zt)) i‖ ≤ ρ * w i) → ∀ i, ‖z i - zt i‖ ≤ ρ / (1 - q) * w i := by
  -- The size of a vector `e` from the size of `Y D e`.
  have key : ∀ (e : Fin n → ℂ) (ρ : ℝ), (∀ i, ‖(Y *ᵥ (D *ᵥ e)) i‖ ≤ ρ * w i) →
      ∀ i, ‖e i‖ ≤ ρ / (1 - q) * w i := by
    intro e ρ he i
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖e j‖ / w j) hne
    set T := ‖e m‖ / w m with hT
    have hle : ∀ j, ‖e j‖ ≤ T * w j := fun j => by
      have := hm j (Finset.mem_univ j)
      rwa [div_le_iff₀ (hw j)] at this
    have hsplit : e m = ((1 - Y * D) *ᵥ e) m + (Y *ᵥ (D *ᵥ e)) m := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      simp
    have hT0 : 0 ≤ T := div_nonneg (norm_nonneg _) (hw m).le
    have h1 : ‖((1 - Y * D) *ᵥ e) m‖ ≤ T * (q * w m) := by
      calc ‖((1 - Y * D) *ᵥ e) m‖ ≤ ∑ j, ‖(1 - Y * D) m j * e j‖ := by
            simp only [Matrix.mulVec, dotProduct]
            exact norm_sum_le _ _
        _ ≤ ∑ j, T * (‖(1 - Y * D) m j‖ * w j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          have := mul_le_mul_of_nonneg_left (hle j) (norm_nonneg ((1 - Y * D) m j))
          linarith
        _ = T * ∑ j, ‖(1 - Y * D) m j‖ * w j := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h m) hT0
    have h2 : ‖e m‖ ≤ T * (q * w m) + ρ * w m := by
      calc ‖e m‖ = ‖((1 - Y * D) *ᵥ e) m + (Y *ᵥ (D *ᵥ e)) m‖ := by rw [← hsplit]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (he m))
    have h3 : T * w m = ‖e m‖ := div_mul_cancel₀ _ (hw m).ne'
    have h4 : T ≤ ρ / (1 - q) := by
      rw [le_div_iff₀ (by linarith)]
      have : T * (1 - q) * w m ≤ ρ * w m := by nlinarith
      exact le_of_mul_le_mul_right this (hw m)
    exact (hle i).trans (mul_le_mul_of_nonneg_right h4 (hw i).le)
  have inj : ∀ e, D *ᵥ e = 0 → e = 0 := by
    intro e he
    funext i
    have := key e 0 (fun j => by rw [he]; simp) i
    simpa using this
  have hD : IsUnit D := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have : D *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (inj _ this)
  have hdet := (Matrix.isUnit_iff_isUnit_det D).1 hD
  refine ⟨D⁻¹ *ᵥ F, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro z' hz'
    rw [← hz', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro zt ρ hr
    refine key (D⁻¹ *ᵥ F - zt) ρ fun i => ?_
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    exact hr i

/-! ### The machine -/

variable {n : ℕ}

/-- The matrices of a part, over the reals. -/
noncomputable def Part.real (A : Part n) : LinearVibration (Fin n) ℝ where
  M := fun i j => (A.M i j : ℝ)
  C := fun i j => (A.C i j : ℝ)
  K := fun i j => (A.K i j : ℝ)

/-- The machine `V + p₁ B₁ + p₂ B₂ + …`. -/
noncomputable def machine (V : LinearVibration (Fin n) ℝ) :
    List (Part n) → List ℝ → LinearVibration (Fin n) ℝ
  | B :: Bs, x :: xs =>
    machine ⟨V.M + x • B.real.M, V.C + x • B.real.C, V.K + x • B.real.K⟩ Bs xs
  | _, _ => V

/-- **The machine for the uncertain values `p`**: its mass, damping and stiffness matrices are
`base + p₁ parts₁ + p₂ parts₂ + …`. -/
noncomputable def System.at (S : System n) (p : List ℝ) : LinearVibration (Fin n) ℝ :=
  machine S.base.real S.parts p

/-- The complex matrix `K + i ω C − ω² M`. -/
noncomputable def dyn (V : LinearVibration (Fin n) ℝ) (ω : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (V.K i j : ℂ) + I * (ω : ℂ) * (V.C i j : ℂ) - (ω : ℂ) ^ 2 * (V.M i j : ℂ)

/-- What the uncertain values add to `dyn`. -/
noncomputable def dynParts (ω : ℝ) : List (Part n) → List ℝ → Matrix (Fin n) (Fin n) ℂ
  | B :: Bs, x :: xs => (x : ℂ) • dyn B.real ω + dynParts ω Bs xs
  | _, _ => 0

lemma dyn_machine (ω : ℝ) : ∀ (V : LinearVibration (Fin n) ℝ) (Bs : List (Part n)) (p : List ℝ),
    dyn (machine V Bs p) ω = dyn V ω + dynParts ω Bs p
  | V, [], p => by cases p <;> simp [machine, dynParts]
  | V, B :: Bs, [] => by simp [machine, dynParts]
  | V, B :: Bs, x :: xs => by
    rw [machine, dyn_machine ω _ Bs xs, dynParts, ← add_assoc]
    congr 1
    ext i j
    simp only [dyn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

lemma combine_real : ∀ (A : Part n) (Bs : List (Part n)) (xs : List ℚ),
    (A.combine Bs xs).real = machine A.real Bs (xs.map fun x : ℚ => (x : ℝ))
  | A, [], xs => by cases xs <;> simp [Part.combine, machine]
  | A, B :: Bs, [] => by simp [Part.combine, machine]
  | A, B :: Bs, x :: xs => by
    rw [Part.combine, combine_real _ Bs xs, List.map_cons, machine]
    congr 1
    simp only [Part.addMul, MatQ.memo_eq, Part.real]
    congr 1 <;> ext i j <;> simp <;> rfl

/-- The uncertain values lie in their ranges. -/
def InRanges (p : List ℝ) (Is : List (Interval ℚ)) : Prop :=
  List.Forall₂ (fun x I => ((I.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((I.hi : ℚ) : ℝ)) p Is

/-! ### The matrices in whole numbers -/

/-- `K + i x C − x² M` for a part in whole numbers. -/
noncomputable def dynZ (A : ZPart n) (x : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (A.K[i][j] : ℂ) + I * (x : ℂ) * (A.C[i][j] : ℂ) - (x : ℂ) ^ 2 * (A.M[i][j] : ℂ)

/-- What deviations `π` of the uncertain values add. -/
noncomputable def devZ (x : ℝ) : List (ZPart n) → List ℝ → Matrix (Fin n) (Fin n) ℂ
  | B :: Bs, π :: πs => (π : ℂ) • dynZ B x + devZ x Bs πs
  | _, _ => 0

lemma zmat_get (f : Fin n → Fin n → ℤ) (i j : Fin n) : (zmat f)[i][j] = f i j := by
  simp [zmat]

lemma dynZ_lin (c t : ℤ) (A B : ZPart n) (x : ℝ) :
    dynZ (ZPart.lin c A t B) x = (c : ℂ) • dynZ A x + (t : ℂ) • dynZ B x := by
  ext i j
  simp only [dynZ, ZPart.lin, zmat_get, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Counting the frequency in units of `1 / μ`. -/
lemma dynZ_scale (ν μ : ℤ) (A : ZPart n) (x : ℝ) :
    dynZ (A.scale ν μ) (μ * x) = ((ν : ℂ) * (μ : ℂ) ^ 2) • dynZ A x := by
  ext i j
  simp only [dynZ, ZPart.scale, zmat_get, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma devZ_scale (μ : ℤ) (x : ℝ) : ∀ (Bs : List (ZPart n)) (πs : List ℝ),
    devZ (μ * x) (Bs.map (·.scale 1 μ)) πs = (μ : ℂ) ^ 2 • devZ x Bs πs
  | [], πs => by cases πs <;> simp [devZ]
  | _ :: _, [] => by simp [devZ]
  | B :: Bs, π :: πs => by
    simp only [List.map_cons, devZ, dynZ_scale, devZ_scale μ x Bs πs, smul_add, smul_smul]
    congr 2
    push_cast
    ring

/-- What `ZPart.ok` checks. -/
lemma dynZ_ok {L : ℤ} {Z : ZPart n} {A : Part n} (h : Z.ok L A = true) (ω : ℝ) :
    dynZ Z ω = (L : ℂ) • dyn A.real ω := by
  simp only [ZPart.ok, ZMat.ok, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  ext i j
  have c : ∀ {z : ℤ} {a : ℚ}, (z : ℚ) = L * a → (z : ℂ) = L * (a : ℂ) := fun h => by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h
  simp only [dynZ, dyn, Part.real, Matrix.smul_apply, smul_eq_mul, c (h1 i j), c (h2 i j),
    c (h3 i j)]
  push_cast
  ring

/-- The deviations `ν p − T`. -/
noncomputable def devs (ν : ℤ) : List ℝ → List ℤ → List ℝ
  | p :: ps, t :: ts => (ν * p - t) :: devs ν ps ts
  | _, _ => []

/-- The matrix in the middle of a box and the deviations from it make the machine at `p`. -/
lemma centre_dev {L ν : ℤ} (ω : ℝ) : ∀ {Zs : List (ZPart n)} {Bs : List (Part n)} (A : ZPart n)
    {p : List ℝ} {T : List ℤ}, allPairs (fun z A => z.ok L A) Zs Bs = true →
    p.length = T.length →
      dynZ (A.combine Zs T) ω + devZ ω Zs (devs ν p T) =
        dynZ A ω + ((ν : ℂ) * L) • dynParts ω Bs p
  | [], [], A, p, T, _, _ => by cases p <;> cases T <;> simp [ZPart.combine, devZ, dynParts]
  | [], _ :: _, _, _, _, h, _ => by simp [allPairs] at h
  | _ :: _, [], _, _, _, h, _ => by simp [allPairs] at h
  | Z :: Zs, B :: Bs, A, [], [], _, _ => by simp [ZPart.combine, devZ, dynParts, devs]
  | Z :: Zs, B :: Bs, A, [], _ :: _, _, h => by simp at h
  | Z :: Zs, B :: Bs, A, _ :: _, [], _, h => by simp at h
  | Z :: Zs, B :: Bs, A, p :: ps, t :: ts, h, hl => by
    simp only [allPairs, Bool.and_eq_true] at h
    have ih := centre_dev (ν := ν) ω (ZPart.lin 1 A t Z) h.2 (by simpa using hl)
    simp only [ZPart.combine, devs, devZ, dynParts]
    rw [← add_assoc, add_right_comm, ih, dynZ_lin, dynZ_ok h.1]
    simp only [smul_smul, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- The deviations lie within the half widths. -/
lemma devs_le {ν : ℤ} (hν : 0 < ν) : ∀ {p : List ℝ} {Is : List (Interval ℚ)} {T R : List ℤ},
    InRanges p Is → allPairs (fun (t : ℤ) I => decide ((t : ℚ) = ν * mid I)) T Is = true →
      allPairs (fun (r : ℤ) I => decide ((r : ℚ) = ν * rad I)) R Is = true →
      p.length = T.length ∧ List.Forall₂ (fun (π : ℝ) (r : ℤ) => |π| ≤ r) (devs ν p T) R
  | [], [], [], [], _, _, _ => by simp [devs]
  | _, [], _ :: _, _, _, h, _ => by simp [allPairs] at h
  | _, [], _, _ :: _, _, _, h => by simp [allPairs] at h
  | _, _ :: _, [], _, _, h, _ => by simp [allPairs] at h
  | _, _ :: _, _, [], _, _, h => by simp [allPairs] at h
  | x :: p, J :: Is, t :: T, r :: R, .cons hx hp, h1, h2 => by
    simp only [allPairs, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    obtain ⟨ih1, ih2⟩ := devs_le hν hp h1.2 h2.2
    refine ⟨by simpa using ih1, .cons ?_ ih2⟩
    have e1 : (t : ℝ) = ν * ((J.lo + J.hi) / 2) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h1.1
      simp only [mid] at this
      push_cast at this
      exact this
    have e2 : (r : ℝ) = ν * ((J.hi - J.lo) / 2) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h2.1
      simp only [rad] at this
      push_cast at this
      exact this
    have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos hν']
    refine mul_le_mul_of_nonneg_left ?_ hν'.le
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]

/-- The effect of the deviations on anything linear in the matrix. -/
lemma parts_bound (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (f : Prod n → ℤ) (g : ZPart n → Prod n)
    (x : ℝ) : ∀ (Bs : List (ZPart n)) (πs : List ℝ) (R : List ℤ),
      List.Forall₂ (fun (π : ℝ) (r : ℤ) => |π| ≤ r) πs R →
      (∀ B ∈ Bs, 2 * ‖Φ (dynZ B x)‖ ≤ ((f (g B) : ℤ) : ℝ)) →
      2 * ‖Φ (devZ x Bs πs)‖ ≤ ((sumParts f (Bs.map g) R : ℤ) : ℝ)
  | [], πs, R, _, _ => by cases πs <;> simp [devZ, sumParts]
  | B :: Bs, _, _, .nil, _ => by simp [devZ, sumParts]
  | B :: Bs, π :: πs, r :: R, .cons hπ hs, hB => by
    have ih := parts_bound Φ f g x Bs πs R hs fun B' h' => hB B' (List.mem_cons_of_mem _ h')
    have h1 := hB B List.mem_cons_self
    simp only [List.map_cons, devZ, sumParts, map_add, map_smul, smul_eq_mul]
    have hr : (0 : ℝ) ≤ r := (abs_nonneg _).trans hπ
    have h2 : 2 * ‖(π : ℂ) * Φ (dynZ B x)‖ ≤ r * (f (g B) : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc 2 * (|π| * ‖Φ (dynZ B x)‖) = |π| * (2 * ‖Φ (dynZ B x)‖) := by ring
        _ ≤ _ := mul_le_mul hπ h1 (by positivity) hr
    push_cast
    have := norm_add_le ((π : ℂ) * Φ (dynZ B x)) (Φ (devZ x Bs πs))
    linarith

/-! ### Products -/

lemma sum_filterMap (f g : Fin n → ℤ) : ∀ l : List (Fin n),
    ((l.filterMap fun k => if g k = 0 then none else some (k, g k)).map
      fun e => f e.1 * e.2).sum = (l.map fun k => f k * g k).sum
  | [] => by simp
  | k :: l => by
    by_cases h : g k = 0
    · rw [List.filterMap_cons_none (by simp [h]), sum_filterMap f g l]
      simp [h]
    · rw [List.filterMap_cons_some (b := (k, g k)) (by simp [h]), List.map_cons, List.sum_cons,
        sum_filterMap f g l]
      simp

lemma rowTimes_eq (a : Vector ℤ n) (B : ZMat n) (j : Fin n) :
    rowTimes a (columns B)[j] = ∑ k : Fin n, a[k] * B[k][j] := by
  have : (columns B)[j] = (List.finRange n).filterMap fun k : Fin n =>
      if B[k][j] = 0 then none else some (k, B[k][j]) := by simp [columns]
  rw [rowTimes, this, sum_filterMap (fun k : Fin n => a[k]) (fun k : Fin n => B[k][j]),
    Fin.sum_univ_def]

/-- The matrix `P + i Q`. -/
noncomputable def cmat (P Q : ZMat n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (⟨P[i][j], Q[i][j]⟩ : CZ).toC

lemma prodMat_eq (P Q A : ZMat n) (i j : Fin n) :
    ((prodMat P Q A)[i][j]).toC = ∑ k : Fin n, cmat P Q i k * (A[k][j] : ℂ) := by
  have : (prodMat P Q A)[i][j] =
      ⟨rowTimes P[i] (columns A)[j], rowTimes Q[i] (columns A)[j]⟩ := by
    simp [prodMat]
  rw [this, rowTimes_eq, rowTimes_eq]
  apply Complex.ext <;> simp [CZ.toC, cmat]

/-- `Prod.poly` is the entry of `(P + i Q) (K + i ω C − ω² M)`. -/
lemma poly_eq (P Q : ZMat n) (A : ZPart n) (ω₀ : ℤ) (δ : ℝ) (i j : Fin n) :
    evalP δ ((prod P Q A).poly ω₀ i j) = (cmat P Q * dynZ A (ω₀ + δ)) i j := by
  rw [Prod.poly, evalP_quadPoly]
  simp only [prod, prodMat_eq, Matrix.mul_apply, dynZ, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-! ### Loads, motions and outputs -/

/-- The load `F` at frequency `ω` as a complex vector: `f₀ + i ω f₁ − ω² f₂`. -/
noncomputable def Load.amp (F : Load n) (ω : ℝ) (i : Fin n) : ℂ :=
  (F.f₀ i : ℂ) + I * (ω : ℂ) * (F.f₁ i : ℂ) - (ω : ℂ) ^ 2 * (F.f₂ i : ℂ)

/-- **The load as a function of time**, for the reference motion `s(t) = cos(ω t)`:
`f₀ s(t) + f₁ s'(t) + f₂ s''(t)`. -/
noncomputable def Load.force (F : Load n) (ω t : ℝ) (i : Fin n) : ℝ :=
  F.f₀ i * Real.cos (ω * t) + F.f₁ i * (-ω * Real.sin (ω * t)) +
    F.f₂ i * (-ω ^ 2 * Real.cos (ω * t))

/-- `x` (with velocity `v` and acceleration `a`) moves as the machine `V` under the load `f(t)`:
`M a + C v + K x = f(t)` at every time. -/
def Moves (V : LinearVibration (Fin n) ℝ) (f : ℝ → Fin n → ℝ) (x v a : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
    V.M *ᵥ a t + V.C *ᵥ v t + V.K *ᵥ x t = f t

/-- **The steady motion** `x(t) = Re (z e^{iωt})`: every coordinate swings at the frequency `ω`,
with the amplitude `|zᵢ|`. -/
noncomputable def steady (z : Fin n → ℂ) (ω t : ℝ) (i : Fin n) : ℝ :=
  (z i * Complex.exp (I * ((ω * t : ℝ) : ℂ))).re

/-- The output at one time, from the displacements, velocities and accelerations. -/
noncomputable def Output.value (o : Output n) (x v a : Fin n → ℝ) : ℝ :=
  ∑ i, (o.c₀ i * x i + o.c₁ i * v i + o.c₂ i * a i)

/-- The complex amplitudes of the velocity. -/
noncomputable def vel (z : Fin n → ℂ) (ω : ℝ) (i : Fin n) : ℂ := I * (ω : ℂ) * z i

/-- **What is proved at one frequency, for one machine.** Under each load there is exactly one
steady motion `x(t) = Re (z e^{iωt})` that obeys the equation of motion, and along it every output
stays within its limit at every time. -/
def System.Good (S : System n) (V : LinearVibration (Fin n) ℝ) (ω : ℝ) : Prop :=
  ∀ F ∈ S.loads, ∃ z : Fin n → ℂ,
    Moves V (F.force ω) (steady z ω) (steady (vel z ω) ω) (steady (vel (vel z ω) ω) ω) ∧
    (∀ z' : Fin n → ℂ, Moves V (F.force ω) (steady z' ω) (steady (vel z' ω) ω)
      (steady (vel (vel z' ω) ω) ω) → steady z' ω = steady z ω) ∧
    ∀ o ∈ S.outs, ∀ t : ℝ, |o.value (steady z ω t) (steady (vel z ω) ω t)
      (steady (vel (vel z ω) ω) ω t)| ≤ o.limit

lemma hasDerivAt_steady (z : Fin n → ℂ) (ω t : ℝ) :
    HasDerivAt (steady z ω) (steady (vel z ω) ω t) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h1 : HasDerivAt (fun t : ℝ => I * ((ω * t : ℝ) : ℂ)) (I * (ω : ℂ)) t := by
    have h0 : HasDerivAt (fun t : ℝ => ((ω * t : ℝ) : ℂ)) ((ω * 1 : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).const_mul ω).ofReal_comp
    simpa using h0.const_mul I
  have h2 := (h1.cexp.const_mul (z i))
  have h3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2)
  refine h3.congr_deriv ?_
  simp only [steady, vel, Complex.reCLM_apply]
  congr 1
  ring

lemma re_sum_mul (a : Fin n → ℝ) (z : Fin n → ℂ) (e : ℂ) :
    ∑ j, a j * (z j * e).re = ((∑ j, (a j : ℂ) * z j) * e).re := by
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]

/-- The left side of the equation of motion along a steady motion. -/
lemma steady_lhs (V : LinearVibration (Fin n) ℝ) (z : Fin n → ℂ) (ω t : ℝ) (i : Fin n) :
    (V.M *ᵥ steady (vel (vel z ω) ω) ω t + V.C *ᵥ steady (vel z ω) ω t +
      V.K *ᵥ steady z ω t) i = ((dyn V ω *ᵥ z) i * Complex.exp (I * ((ω * t : ℝ) : ℂ))).re := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, steady, re_sum_mul, ← Complex.add_re,
    ← add_mul]
  congr 2
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dyn, vel]
  linear_combination (V.M i j : ℂ) * ω ^ 2 * z j * Complex.I_sq

lemma force_eq (F : Load n) (ω t : ℝ) (i : Fin n) :
    F.force ω t i = (F.amp ω i * Complex.exp (I * ((ω * t : ℝ) : ℂ))).re := by
  have hc : (Complex.exp (I * ((ω * t : ℝ) : ℂ))).re = Real.cos (ω * t) := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re _
  have hs : (Complex.exp (I * ((ω * t : ℝ) : ℂ))).im = Real.sin (ω * t) := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im _
  rw [Complex.mul_re, hc, hs]
  simp [Load.force, Load.amp, pow_two]
  ring

/-- `z` with `(K + iωC − ω²M) z = F(ω)` gives a steady motion. -/
theorem moves_steady {V : LinearVibration (Fin n) ℝ} {F : Load n} {ω : ℝ} {z : Fin n → ℂ}
    (h : dyn V ω *ᵥ z = F.amp ω) :
    Moves V (F.force ω) (steady z ω) (steady (vel z ω) ω) (steady (vel (vel z ω) ω) ω) := by
  refine fun t => ⟨hasDerivAt_steady _ _ _, hasDerivAt_steady _ _ _, funext fun i => ?_⟩
  rw [steady_lhs, h, force_eq]

lemma steady_sub (z z' : Fin n → ℂ) (ω t : ℝ) :
    steady (z - z') ω t = steady z ω t - steady z' ω t := by
  funext i
  simp only [steady, Pi.sub_apply, sub_mul, Complex.sub_re]

lemma vel_sub (z z' : Fin n → ℂ) (ω : ℝ) : vel (z - z') ω = vel z ω - vel z' ω := by
  funext i
  simp only [vel, Pi.sub_apply, mul_sub]

/-- **The steady motion is unique** when `K + iωC − ω²M` has an inverse. -/
theorem steady_unique {V : LinearVibration (Fin n) ℝ} {f : ℝ → Fin n → ℝ} {ω : ℝ}
    (hinj : ∀ e, dyn V ω *ᵥ e = 0 → e = 0) {z z' : Fin n → ℂ}
    (h : Moves V f (steady z ω) (steady (vel z ω) ω) (steady (vel (vel z ω) ω) ω))
    (h' : Moves V f (steady z' ω) (steady (vel z' ω) ω) (steady (vel (vel z' ω) ω) ω)) :
    steady z' ω = steady z ω := by
  -- The difference `e` obeys `Re (D e e^{iωt}) = 0` at every time.
  have hz : ∀ t i, ((dyn V ω *ᵥ (z' - z)) i * Complex.exp (I * ((ω * t : ℝ) : ℂ))).re = 0 := by
    intro t i
    rw [← steady_lhs, vel_sub, vel_sub, steady_sub, steady_sub, steady_sub, Matrix.mulVec_sub,
      Matrix.mulVec_sub, Matrix.mulVec_sub]
    have e1 := congrFun (h t).2.2 i
    have e2 := congrFun (h' t).2.2 i
    simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 ⊢
    linarith
  by_cases hω : ω = 0
  · -- A constant motion: only the real part counts.
    subst hω
    have hr : dyn V 0 *ᵥ (fun i => (((z' - z) i).re : ℂ)) = 0 := by
      funext i
      have := hz 0 i
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at this
      have hd : ∀ j, dyn V 0 i j = ((V.K i j : ℝ) : ℂ) := fun j => by simp [dyn]
      simp only [Matrix.mulVec, dotProduct, hd, Complex.re_sum, Complex.re_ofReal_mul] at this
      simp only [Matrix.mulVec, dotProduct, hd, Pi.zero_apply]
      exact_mod_cast this
    have h0 := hinj _ hr
    funext t i
    have := congrFun h0 i
    simp only [Pi.sub_apply, Pi.zero_apply, Complex.ofReal_eq_zero, Complex.sub_re] at this
    simp only [steady, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    linarith
  · have hD : dyn V ω *ᵥ (z' - z) = 0 := by
      funext i
      have a0 := hz 0 i
      have a1 := hz (Real.pi / 2 / ω) i
      rw [mul_div_cancel₀ _ hω, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two] at a1
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_one,
        one_mul, zero_add, Complex.mul_I_re, neg_eq_zero] at a0 a1
      exact Complex.ext a0 a1
    rw [sub_eq_zero.1 (hinj _ hD)]

/-- An output along a steady motion. -/
lemma value_steady (o : Output n) (z : Fin n → ℂ) (ω t : ℝ) :
    o.value (steady z ω t) (steady (vel z ω) ω t) (steady (vel (vel z ω) ω) ω t) =
      ((∑ i, ((o.c₀ i : ℂ) + I * (ω : ℂ) * (o.c₁ i : ℂ) - (ω : ℂ) ^ 2 * (o.c₂ i : ℂ)) * z i) *
        Complex.exp (I * ((ω * t : ℝ) : ℂ))).re := by
  have e : ∀ c : ℚ, ((c : ℝ) : ℂ) = (c : ℂ) := fun c => by simp
  simp only [Output.value, steady, Finset.sum_add_distrib, re_sum_mul, ← Complex.add_re,
    ← add_mul, e]
  congr 2
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vel]
  linear_combination (o.c₂ j : ℂ) * ω ^ 2 * z j * Complex.I_sq

lemma abs_re_exp_le (y : ℂ) (x : ℝ) : |(y * Complex.exp (I * (x : ℂ))).re| ≤ ‖y‖ := by
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### Soundness of the check of one box -/

/-- The three vectors at the frequency `x`, for whole numbers. -/
noncomputable def ampZ (F : ZTriple n) (x : ℝ) (i : Fin n) : ℂ :=
  (F.a₀[i] : ℂ) + I * (x : ℂ) * (F.a₁[i] : ℂ) - (x : ℂ) ^ 2 * (F.a₂[i] : ℂ)

lemma ampZ_scale (ν μ : ℤ) (F : ZTriple n) (x : ℝ) (i : Fin n) :
    ampZ (F.scale ν μ) (μ * x) i = (ν : ℂ) * (μ : ℂ) ^ 2 * ampZ F x i := by
  simp only [ampZ, ZTriple.scale, Fin.getElem_fin, Vector.getElem_ofFn]
  push_cast
  ring

lemma cast_ok {L : ℤ} {z : Vector ℤ n} {v : Fin n → ℚ} (h : vecOk L z v = true) (i : Fin n) :
    (z[i] : ℂ) = L * (v i : ℂ) := by
  simp only [vecOk, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at h
  exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) (h i)

lemma cast_sumZ (f : Fin n → ℤ) : ((sumZ f : ℤ) : ℝ) = ∑ i, ((f i : ℤ) : ℝ) := by
  rw [sumZ, ← Fin.sum_univ_def]
  push_cast
  rfl

lemma le_maxOver (f : Fin n → ℚ) (i : Fin n) : f i ≤ maxOver f := by
  have h : ∀ l : List (Fin n), i ∈ l → f i ≤ l.foldr (fun i a => max (f i) a) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro hi
      rcases List.mem_cons.1 hi with rfl | h'
      · exact le_max_left _ _
      · exact (ih h').trans (le_max_right _ _)
  exact h _ (List.mem_finRange i)

section Leaf

variable {l : Leaf n}

/-- The approximate inverse `(P + i Q) / σ`. -/
noncomputable def Leaf.inv (l : Leaf n) : Matrix (Fin n) (Fin n) ℂ :=
  ((l.σ : ℂ)⁻¹) • cmat l.P l.Q

/-- From a bound of `σ X`, a bound of `X`. -/
lemma unscale {σ : ℤ} (hσ : 0 < σ) {X Y : ℂ} {b : ℝ} (e : Y = (σ : ℂ) * X) (h : 2 * ‖Y‖ ≤ b) :
    ‖X‖ ≤ b / (2 * σ) := by
  have hs : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hn : ‖(σ : ℂ)‖ = σ := by
    rw [Complex.norm_intCast, abs_of_pos hs]
  rw [e, norm_mul, hn] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The contraction bound over the box, for the matrix `D = centre + deviations`. -/
lemma factor_spec {A : ZPart n} {Bs : List (ZPart n)} {πs : List ℝ}
    (hπ : List.Forall₂ (fun (π : ℝ) (r : ℤ) => |π| ≤ r) πs l.R) {δ : ℝ} (hδ : |δ| ≤ l.H)
    (hσ : 0 < l.σ) (hw : ∀ i : Fin n, 0 < l.w[i]) (i : Fin n) :
    ∑ j, ‖(1 - l.inv * (dynZ A (l.W + δ) + devZ (l.W + δ) Bs πs)) i j‖ * (l.w[j] : ℝ) ≤
      ((factor l (prod l.P l.Q A) (Bs.map (prod l.P l.Q)) : ℚ) : ℝ) * (l.w[i] : ℝ) := by
  have hs : (0 : ℝ) < l.σ := by exact_mod_cast hσ
  have hwi : (0 : ℚ) < ((2 * l.σ * l.w[i] : ℤ) : ℚ) := by
    exact_mod_cast mul_pos (mul_pos two_pos hσ) (hw i)
  have h1 := le_maxOver (fun i => ((sumZ fun j =>
    (bnd2 l.H (addP [⟨if i = j then l.σ else 0, 0⟩] (negP ((prod l.P l.Q A).poly l.W i j))) +
      sumParts (fun Y => bnd2 l.H (Y.poly l.W i j)) (Bs.map (prod l.P l.Q)) l.R) *
        l.w[j] : ℤ) : ℚ) / ((2 * l.σ * l.w[i] : ℤ) : ℚ)) i
  rw [← factor, div_le_iff₀ hwi] at h1
  have h2 := Rat.cast_le (K := ℝ).2 h1
  rw [Rat.cast_intCast, cast_sumZ] at h2
  push_cast at h2
  have h3 : ∑ j, ‖(1 - l.inv * (dynZ A (l.W + δ) + devZ (l.W + δ) Bs πs)) i j‖ *
      (l.w[j] : ℝ) ≤ ∑ j, (((bnd2 l.H (addP [⟨if i = j then l.σ else 0, 0⟩]
        (negP ((prod l.P l.Q A).poly l.W i j))) : ℤ) : ℝ) +
          ((sumParts (fun Y => bnd2 l.H (Y.poly l.W i j)) (Bs.map (prod l.P l.Q)) l.R : ℤ) : ℝ)) *
            (l.w[j] : ℝ) / (2 * l.σ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast (hw j).le)
    let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun D => (cmat l.P l.Q * D) i j
        map_add' := fun D D' => by simp [Matrix.mul_add]
        map_smul' := fun c D => by simp }
    have hB : ∀ B ∈ Bs, 2 * ‖Φ (dynZ B (l.W + δ))‖ ≤
        ((bnd2 l.H ((prod l.P l.Q B).poly l.W i j) : ℤ) : ℝ) := fun B _ => by
      have := norm_evalP_le hδ ((prod l.P l.Q B).poly l.W i j)
      rwa [poly_eq] at this
    have h3 := parts_bound Φ (fun Y => bnd2 l.H (Y.poly l.W i j)) (prod l.P l.Q) (l.W + δ) Bs πs
      l.R hπ hB
    have h4 := norm_evalP_le hδ (addP [⟨if i = j then l.σ else 0, 0⟩]
      (negP ((prod l.P l.Q A).poly l.W i j)))
    rw [evalP_addP, evalP_negP, poly_eq] at h4
    refine unscale (Y := (evalP δ [⟨if i = j then l.σ else 0, 0⟩] +
      -(cmat l.P l.Q * dynZ A (l.W + δ)) i j) - Φ (devZ (l.W + δ) Bs πs)) hσ ?_ ?_
    · have e1 : evalP δ [⟨if i = j then l.σ else 0, 0⟩] =
          (l.σ : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
        simp only [evalP, CZ.toC_real, mul_zero, add_zero, Matrix.one_apply]
        split_ifs <;> simp
      have hsc : (l.σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      rw [e1]
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Leaf.inv, Matrix.sub_apply, Matrix.smul_mul,
        Matrix.smul_apply, Matrix.mul_add, Matrix.add_apply, smul_eq_mul]
      field_simp
      ring
    · have := norm_sub_le (evalP δ [⟨if i = j then l.σ else 0, 0⟩] +
        -(cmat l.P l.Q * dynZ A (l.W + δ)) i j) (Φ (devZ (l.W + δ) Bs πs))
      linarith
  refine h3.trans ?_
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  linarith

/-- The error of the approximate response over the box. -/
lemma solError_spec {A : ZPart n} {Bs : List (ZPart n)} {πs : List ℝ}
    (hπ : List.Forall₂ (fun (π : ℝ) (r : ℤ) => |π| ≤ r) πs l.R) {δ : ℝ} (hδ : |δ| ≤ l.H)
    (hσ : 0 < l.σ) (hw : ∀ i : Fin n, 0 < l.w[i]) (F : ZTriple n) (z : Vector CPoly n)
    (i : Fin n) :
    ‖(l.inv *ᵥ ((l.τ : ℂ) • ampZ F (l.W + δ) -
      (dynZ A (l.W + δ) + devZ (l.W + δ) Bs πs) *ᵥ fun j => evalP δ z[j])) i‖ ≤
        ((solError l A (Bs.map (prod l.P l.Q)) F z : ℚ) : ℝ) * (l.w[i] : ℝ) := by
  have hs : (0 : ℝ) < l.σ := by exact_mod_cast hσ
  have hwi : (0 : ℚ) < ((2 * l.σ * l.w[i] : ℤ) : ℚ) := by
    exact_mod_cast mul_pos (mul_pos two_pos hσ) (hw i)
  have h1 := le_maxOver (fun i =>
    ((bnd2 l.H (sumP fun j => mulP [⟨l.P[i][j], l.Q[i][j]⟩] (residual A l.τ F l.W z j)) +
      sumParts (fun Y => bnd2 l.H (sumP fun j => mulP (Y.poly l.W i j) z[j]))
        (Bs.map (prod l.P l.Q)) l.R : ℤ) : ℚ) / ((2 * l.σ * l.w[i] : ℤ) : ℚ)) i
  have e0 : solError l A (Bs.map (prod l.P l.Q)) F z = maxOver fun i =>
      ((bnd2 l.H (sumP fun j => mulP [⟨l.P[i][j], l.Q[i][j]⟩] (residual A l.τ F l.W z j)) +
        sumParts (fun Y => bnd2 l.H (sumP fun j => mulP (Y.poly l.W i j) z[j]))
          (Bs.map (prod l.P l.Q)) l.R : ℤ) : ℚ) / ((2 * l.σ * l.w[i] : ℤ) : ℚ) := by
    simp [solError]
  rw [← e0, div_le_iff₀ hwi] at h1
  have h2 := Rat.cast_le (K := ℝ).2 h1
  push_cast at h2
  let zt : Fin n → ℂ := fun j => evalP δ z[j]
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun D => ((cmat l.P l.Q * D) *ᵥ zt) i
      map_add' := fun D D' => by simp [Matrix.mul_add, Matrix.add_mulVec]
      map_smul' := fun c D => by simp [Matrix.smul_mulVec] }
  have hB : ∀ B ∈ Bs, 2 * ‖Φ (dynZ B (l.W + δ))‖ ≤
      ((bnd2 l.H (sumP fun j => mulP ((prod l.P l.Q B).poly l.W i j) z[j]) : ℤ) : ℝ) :=
    fun B _ => by
      have := norm_evalP_le hδ (sumP fun j => mulP ((prod l.P l.Q B).poly l.W i j) z[j])
      simp only [evalP_sumP, evalP_mulP, poly_eq] at this
      exact this
  have h3 := parts_bound Φ (fun Y => bnd2 l.H (sumP fun j => mulP (Y.poly l.W i j) z[j]))
    (prod l.P l.Q) (l.W + δ) Bs πs l.R hπ hB
  have h4 := norm_evalP_le hδ
    (sumP fun j => mulP [⟨l.P[i][j], l.Q[i][j]⟩] (residual A l.τ F l.W z j))
  have e1 : evalP δ (sumP fun j => mulP [⟨l.P[i][j], l.Q[i][j]⟩] (residual A l.τ F l.W z j)) =
      (cmat l.P l.Q *ᵥ ((l.τ : ℂ) • ampZ F (l.W + δ) - dynZ A (l.W + δ) *ᵥ zt)) i := by
    simp only [evalP_sumP, evalP_mulP, residual, evalP_addP, evalP_negP, evalP_realPoly,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ea : (((l.τ * F.a₀[j] : ℤ) : ℂ) + I * ((l.W + δ : ℝ) : ℂ) * ((l.τ * F.a₁[j] : ℤ) : ℂ) -
        ((l.W + δ : ℝ) : ℂ) ^ 2 * ((l.τ * F.a₂[j] : ℤ) : ℂ)) =
        (l.τ : ℂ) * ampZ F (l.W + δ) j := by
      simp only [ampZ]; push_cast; ring
    rw [ea]
    simp only [evalP, mul_zero, add_zero, cmat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dynZ, zt,
      Matrix.mulVec, dotProduct, sub_eq_add_neg]
  rw [e1] at h4
  have h5 := unscale (X := (l.inv *ᵥ ((l.τ : ℂ) • ampZ F (l.W + δ) -
      (dynZ A (l.W + δ) + devZ (l.W + δ) Bs πs) *ᵥ zt)) i)
    (Y := (cmat l.P l.Q *ᵥ ((l.τ : ℂ) • ampZ F (l.W + δ) - dynZ A (l.W + δ) *ᵥ zt)) i -
      Φ (devZ (l.W + δ) Bs πs)) hσ (by
      have hsc : (l.σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Leaf.inv, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
        ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply]
      field_simp
      ring) (by
      have := norm_sub_le ((cmat l.P l.Q *ᵥ ((l.τ : ℂ) • ampZ F (l.W + δ) -
        dynZ A (l.W + δ) *ᵥ zt)) i) (Φ (devZ (l.W + δ) Bs πs))
      exact le_trans (by linarith) (add_le_add h4 h3))
  refine h5.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- An output of a response near the approximate one. -/
lemma output_le {o : ZTriple n} {ω₀ h : ℤ} {δ : ℝ} (hδ : |δ| ≤ h) {z : Vector CPoly n}
    {w : Vector ℤ n} {e L : ℚ} {zr : Fin n → ℂ}
    (hz : ∀ i : Fin n, ‖zr i - evalP δ z[i]‖ ≤ ((e : ℚ) : ℝ) * (w[i] : ℝ))
    (hh : hullOk h (outPoly o ω₀ z) (L - outError o ω₀ h w e) = true) :
    ‖∑ i, ampZ o (ω₀ + δ) i * zr i‖ ≤ L := by
  have h1 := hullOk_spec hh hδ
  have ea : ∀ i : Fin n, ampZ o (ω₀ + δ) i = evalP δ (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) :=
    fun i => by rw [evalP_realPoly, ampZ]
  simp only [outPoly, evalP_sumP, evalP_mulP] at h1
  simp only [ea]
  have e1 : ∑ i, evalP δ (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) * zr i =
      ∑ i : Fin n, evalP δ (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) * evalP δ z[i] +
      ∑ i : Fin n, evalP δ (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) * (zr i - evalP δ z[i]) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ‖∑ i : Fin n, evalP δ (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) *
      (zr i - evalP δ z[i])‖ ≤ ((outError o ω₀ h w e : ℚ) : ℝ) := by
    rw [outError, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, cast_sumZ, mul_div_assoc,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    push_cast
    have a := norm_evalP_le hδ (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i])
    have a' : ‖evalP δ (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i])‖ ≤
        ((bnd2 h (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) : ℤ) : ℝ) / 2 := by linarith
    calc _ ≤ ((bnd2 h (realPoly ω₀ o.a₀[i] o.a₁[i] o.a₂[i]) : ℤ) : ℝ) / 2 *
          ((e : ℝ) * (w[i] : ℝ)) :=
          mul_le_mul a' (hz i) (norm_nonneg _) ((norm_nonneg _).trans a')
      _ = _ := by ring
  rw [e1]
  push_cast at h1
  exact (norm_add_le _ _).trans (by linarith)

/-- The check of all loads gives an accepted approximate response for each. -/
lemma solsOk_spec {A : ZPart n} {Ys : List (Prod n)} {outs : List (ZTriple n × ℚ)} {q c : ℚ} :
    ∀ (Fs : List (ZTriple n)) (sols : List (Vector CPoly n)),
      solsOk l A Ys outs q c Fs sols = true → ∀ F ∈ Fs, ∃ z, ∀ o ∈ outs,
        hullOk l.H (outPoly o.1 l.W z)
          (c * o.2 - outError o.1 l.W l.H l.w (solError l A Ys F z / (1 - q))) = true
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [solsOk] at h
  | F :: Fs, z :: sols, h => by
    simp only [solsOk, Bool.and_eq_true, List.all_eq_true] at h
    intro F' hF'
    rcases List.mem_cons.1 hF' with rfl | h'
    · exact ⟨z, h.1⟩
    · exact solsOk_spec Fs sols h.2 F' h'

/-- From a member of the second list, its partner in the first. -/
lemma allPairs_mem {α β : Type} {f : α → β → Bool} : ∀ {as : List α} {bs : List β},
    allPairs f as bs = true → ∀ b ∈ bs, ∃ a ∈ as, f a b = true
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [allPairs] at h
  | _ :: _, [], h => by simp [allPairs] at h
  | a :: as, b :: bs, h => by
    simp only [allPairs, Bool.and_eq_true] at h
    intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | h'
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨a', h1, h2⟩ := allPairs_mem h.2 b' h'
      exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩

lemma allPairs_zip {α β γ δ : Type} {f : α → β → Bool} (g : α → γ) (k : β → δ) :
    ∀ {as : List α} {bs : List β}, allPairs f as bs = true →
      ∀ b ∈ bs, ∃ a, f a b = true ∧ (g a, k b) ∈ (as.map g).zip (bs.map k)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [allPairs] at h
  | _ :: _, [], h => by simp [allPairs] at h
  | a :: as, b :: bs, h => by
    simp only [allPairs, Bool.and_eq_true] at h
    intro b' hb'
    simp only [List.map_cons, List.zip_cons_cons]
    rcases List.mem_cons.1 hb' with rfl | h'
    · exact ⟨a, h.1, List.mem_cons_self⟩
    · obtain ⟨a', h1, h2⟩ := allPairs_zip g k h.2 b' h'
      exact ⟨a', h1, List.mem_cons_of_mem _ h2⟩

/-- The deviation of a frequency, in the units of a leaf. -/
lemma freq_units {b : Box} (hμ : 0 < l.μ) (hW : (l.W : ℚ) = l.μ * mid b.om)
    (hH : (l.H : ℚ) = l.μ * rad b.om) {ω : ℝ} (h1 : (b.om.lo : ℝ) ≤ ω) (h2 : ω ≤ b.om.hi) :
    |(l.μ : ℝ) * ω - l.W| ≤ l.H := by
  have hμ' : (0 : ℝ) < l.μ := by exact_mod_cast hμ
  have e1 : (l.W : ℝ) = l.μ * ((b.om.lo + b.om.hi) / 2) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hW
    simp only [mid] at this
    push_cast at this
    exact this
  have e2 : (l.H : ℝ) = l.μ * ((b.om.hi - b.om.lo) / 2) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hH
    simp only [rad] at this
    push_cast at this
    exact this
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos hμ']
  refine mul_le_mul_of_nonneg_left ?_ hμ'.le
  rw [abs_le]
  constructor <;> linarith

/-- The matrix of a leaf, with the deviations, is that of the machine at `p`, times `ν μ² L`. -/
lemma centre_spec {S : System n} {Z : ZSystem n} (hbase : Z.base.ok Z.L S.base = true)
    (hparts : allPairs (fun z A => z.ok Z.L A) Z.parts S.parts = true) {p : List ℝ}
    (hlen : p.length = l.T.length) (ω : ℝ) :
    dynZ (l.centre Z) (l.μ * ω) + devZ (l.μ * ω) (Z.parts.map (·.scale 1 l.μ)) (devs l.ν p l.T) =
      ((l.ν : ℂ) * (l.μ : ℂ) ^ 2 * Z.L) • dyn (S.at p) ω := by
  rw [devZ_scale, Leaf.centre, dynZ_scale]
  have e := centre_dev (ν := l.ν) ω (Z.base.scale l.ν 1) hparts hlen
  have e1 : dynZ (Z.base.scale l.ν 1) ω = ((l.ν : ℂ) * Z.L) • dyn S.base.real ω := by
    have := dynZ_scale l.ν 1 Z.base ω
    rw [Int.cast_one, one_mul] at this
    rw [this, dynZ_ok hbase, smul_smul]
    congr 1
    push_cast
    ring
  rw [e1, ← smul_add] at e
  rw [Int.cast_one, one_mul, ← smul_add, e, smul_smul, System.at, dyn_machine]
  congr 1
  ring

/-- A load in the units of a leaf. -/
lemma load_units {L ν μ : ℤ} {F' : ZTriple n} {F : Load n} (h0 : vecOk L F'.a₀ F.f₀ = true)
    (h1 : vecOk L F'.a₁ F.f₁ = true) (h2 : vecOk L F'.a₂ F.f₂ = true) (ω : ℝ) :
    ampZ (F'.scale ν μ) (μ * ω) = ((ν : ℂ) * (μ : ℂ) ^ 2 * L) • F.amp ω := by
  funext i
  rw [ampZ_scale]
  simp only [ampZ, Load.amp, cast_ok h0 i, cast_ok h1 i, cast_ok h2 i, Pi.smul_apply, smul_eq_mul]
  ring

/-- From a solution in the units of a leaf to one of the machine. -/
lemma solve_units {D D' : Matrix (Fin n) (Fin n) ℂ} {Λ τ : ℂ} (hΛ : Λ ≠ 0) (hτ : τ ≠ 0)
    (hD : D' = Λ • D) {f f' z : Fin n → ℂ} (hf : f' = Λ • f) (h : D' *ᵥ z = τ • f') :
    D *ᵥ (τ⁻¹ • z) = f := by
  rw [hD, hf, Matrix.smul_mulVec, smul_comm τ] at h
  rw [Matrix.mulVec_smul, smul_right_injective _ hΛ h, smul_smul, inv_mul_cancel₀ hτ, one_smul]

/-- An output in the units of a leaf. -/
lemma output_units {L μ τ : ℤ} (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ) {o' : ZTriple n}
    {o : Output n} (h0 : vecOk L o'.a₀ o.c₀ = true) (h1 : vecOk L o'.a₁ o.c₁ = true)
    (h2 : vecOk L o'.a₂ o.c₂ = true) (ω : ℝ) (zr : Fin n → ℂ) {B : ℝ}
    (h : ‖∑ i, ampZ (o'.scale 1 μ) (μ * ω) i * zr i‖ ≤ L * (μ * μ) * τ * B) :
    ‖∑ i, ((o.c₀ i : ℂ) + I * (ω : ℂ) * (o.c₁ i : ℂ) - (ω : ℂ) ^ 2 * (o.c₂ i : ℂ)) *
      ((τ : ℂ)⁻¹ • zr) i‖ ≤ B := by
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hc : (0 : ℝ) < L * (μ * μ) * τ := by
    have a : (0 : ℝ) < L := by exact_mod_cast hL
    have b : (0 : ℝ) < μ := by exact_mod_cast hμ
    have c : (0 : ℝ) < τ := by exact_mod_cast hτ
    positivity
  have e : ∑ i, ampZ (o'.scale 1 μ) (μ * ω) i * zr i =
      ((L * (μ * μ) * τ : ℝ) : ℂ) * ∑ i, ((o.c₀ i : ℂ) + I * (ω : ℂ) * (o.c₁ i : ℂ) -
        (ω : ℂ) ^ 2 * (o.c₂ i : ℂ)) * ((τ : ℂ)⁻¹ • zr) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ampZ_scale]
    simp only [ampZ, cast_ok h0 i, cast_ok h1 i, cast_ok h2 i, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h
  exact le_of_mul_le_mul_left h hc

/-- One load of one box: the matrix has no kernel, and the response `z / τ` exists and is near the
approximate one. `D'` is the matrix `D` of the machine in the units of the leaf. -/
lemma load_response {A : ZPart n} {Bs : List (ZPart n)} {πs : List ℝ}
    (hπ : List.Forall₂ (fun (π : ℝ) (r : ℤ) => |π| ≤ r) πs l.R) {δ : ℝ} (hδ : |δ| ≤ l.H)
    (hσ : 0 < l.σ) (hτ : 0 < l.τ) (hw : ∀ i : Fin n, 0 < l.w[i])
    {q : ℚ} (hqe : q = factor l (prod l.P l.Q A) (Bs.map (prod l.P l.Q))) (hq : q < 1)
    {D : Matrix (Fin n) (Fin n) ℂ} {Λ : ℂ} (hΛ : Λ ≠ 0)
    (hD : dynZ A (l.W + δ) + devZ (l.W + δ) Bs πs = Λ • D) {F' : ZTriple n} {f : Fin n → ℂ}
    (hf : ampZ F' (l.W + δ) = Λ • f) (z : Vector CPoly n) :
    (∀ e, D *ᵥ e = 0 → e = 0) ∧ ∃ zr, D *ᵥ ((l.τ : ℂ)⁻¹ • zr) = f ∧
      ∀ i : Fin n, ‖zr i - evalP δ z[i]‖ ≤
        ((solError l A (Bs.map (prod l.P l.Q)) F' z / (1 - q) : ℚ) : ℝ) * (l.w[i] : ℝ) := by
  subst hqe
  have hτc : (l.τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hw' : ∀ i : Fin n, (0 : ℝ) < (l.w[i] : ℝ) := fun i => by exact_mod_cast hw i
  have hq' := Rat.cast_lt (K := ℝ).2 hq
  rw [Rat.cast_one] at hq'
  obtain ⟨zr, hzr, huniq, herr⟩ := solve_bound hw' hq' (factor_spec hπ hδ hσ hw)
    ((l.τ : ℂ) • ampZ F' (l.W + δ))
  refine ⟨fun e he => ?_, zr, solve_units hΛ hτc hD hf hzr, fun i => ?_⟩
  · have h3 : (dynZ A (l.W + δ) + devZ (l.W + δ) Bs πs) *ᵥ e = 0 := by
      rw [hD, Matrix.smul_mulVec, he, smul_zero]
    have := huniq (zr + e) (by rw [Matrix.mulVec_add, hzr, h3, add_zero])
    simpa using this
  · have := herr _ _ (solError_spec hπ hδ hσ hw F' z) i
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    exact this

/-- The factor of a leaf. -/
def Leaf.q (l : Leaf n) (Z : ZSystem n) : ℚ :=
  factor l (prod l.P l.Q (l.centre Z)) ((Z.parts.map (·.scale 1 l.μ)).map (prod l.P l.Q))

/-- What `unitsOk` checks. -/
lemma units_facts {b : Box} (h : unitsOk b l = true) :
    (0 < l.μ ∧ 0 < l.ν ∧ 0 < l.σ ∧ 0 < l.τ) ∧ (l.W : ℚ) = l.μ * mid b.om ∧
      (l.H : ℚ) = l.μ * rad b.om ∧
      allPairs (fun (t : ℤ) I => decide ((t : ℚ) = l.ν * mid I)) l.T b.ps = true ∧
      allPairs (fun (r : ℤ) I => decide ((r : ℚ) = l.ν * rad I)) l.R b.ps = true := by
  simp only [unitsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- What `leafOk` checks. -/
lemma leafOk_facts {S : System n} {Z : ZSystem n} {b : Box} (h : leafOk S Z b l = true) :
    unitsOk b l = true ∧ (∀ i : Fin n, 0 < l.w[i]) ∧ l.q Z < 1 ∧
      solsOk l (l.centre Z) ((Z.parts.map (·.scale 1 l.μ)).map (prod l.P l.Q))
        ((Z.outs.map (·.scale 1 l.μ)).zip (S.outs.map (·.limit))) (l.q Z)
        (Z.L * (l.μ * l.μ) * l.τ) (Z.loads.map (·.scale l.ν l.μ)) l.sols = true := by
  have hYs : (Z.parts.map fun B => prod l.P l.Q (B.scale 1 l.μ)) =
      (Z.parts.map (·.scale 1 l.μ)).map (prod l.P l.Q) := by
    rw [List.map_map]; rfl
  unfold leafOk at h
  simp only [hYs] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1.1, fun i => of_decide_eq_true (h.1.1.2 i (List.mem_finRange i)), h.1.2, h.2⟩

/-- What the check of one box gives, in complex amplitudes: the matrix has no kernel, and each load
has a response that keeps every output within its limit. -/
lemma leafOk_amplitudes {S : System n} {Z : ZSystem n} {b : Box} (hZ : Z.ok S = true)
    (hc : leafOk S Z b l = true) {ω : ℝ} (h1 : (b.om.lo : ℝ) ≤ ω)
    (h2 : ω ≤ b.om.hi) {p : List ℝ} (hp : InRanges p b.ps) (F : Load n) (hF : F ∈ S.loads) :
    (∀ e, dyn (S.at p) ω *ᵥ e = 0 → e = 0) ∧ ∃ z, dyn (S.at p) ω *ᵥ z = F.amp ω ∧
      ∀ o ∈ S.outs, ‖∑ i, ((o.c₀ i : ℂ) + I * (ω : ℂ) * (o.c₁ i : ℂ) -
        (ω : ℂ) ^ 2 * (o.c₂ i : ℂ)) * z i‖ ≤ o.limit := by
  obtain ⟨hu, hw, hq, hsol⟩ := leafOk_facts hc
  obtain ⟨⟨hμ, hν, hσ, hτ⟩, hW, hH, hT, hR⟩ := units_facts hu
  simp only [ZSystem.ok, Bool.and_eq_true, decide_eq_true_eq] at hZ
  obtain ⟨⟨⟨⟨hL, hbase⟩, hparts⟩, hloads⟩, houts⟩ := hZ
  obtain ⟨hlen, hπ⟩ := devs_le hν hp hT hR
  have hD := centre_spec hbase hparts hlen ω
  have hδ := freq_units hμ hW hH h1 h2
  have hΛ0 : (l.ν : ℂ) * (l.μ : ℂ) ^ 2 * Z.L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hν.ne') 
      (pow_ne_zero 2 (Int.cast_ne_zero.2 hμ.ne')))
      (Int.cast_ne_zero.2 hL.ne')
  obtain ⟨F', hF', hok⟩ := allPairs_mem hloads F hF
  simp only [Bool.and_eq_true] at hok
  obtain ⟨z, ho⟩ := solsOk_spec _ _ hsol _ (List.mem_map_of_mem hF')
  have hamp := load_units (ν := l.ν) (μ := l.μ) hok.1.1 hok.1.2 hok.2 ω
  have hx : (l.μ : ℝ) * ω = l.W + (l.μ * ω - l.W) := by ring
  rw [hx] at hD hamp
  obtain ⟨hinj, zr, hzr, he⟩ := load_response hπ hδ hσ hτ hw (q := l.q Z) rfl hq hΛ0 hD hamp z
  refine ⟨hinj, _, hzr, fun o hoS => ?_⟩
  obtain ⟨o', hook, hmem⟩ := allPairs_zip (ZTriple.scale 1 l.μ) (·.limit) houts o hoS
  simp only [Bool.and_eq_true] at hook
  have h3 := ho _ hmem
  dsimp only at h3
  have hout := output_le (o := o'.scale 1 l.μ) hδ he h3
  refine output_units hL hμ hτ hook.1.1 hook.1.2 hook.2 ω zr ?_
  rw [hx]
  push_cast at hout
  exact hout

/-- **The check of one box is sound.** -/
theorem leafOk_spec {S : System n} {Z : ZSystem n} {b : Box} (hZ : Z.ok S = true)
    (hc : leafOk S Z b l = true) {ω : ℝ} (h1 : (b.om.lo : ℝ) ≤ ω)
    (h2 : ω ≤ b.om.hi) {p : List ℝ} (hp : InRanges p b.ps) : S.Good (S.at p) ω := by
  intro F hF
  obtain ⟨hinj, z, hz, ho⟩ := leafOk_amplitudes hZ hc h1 h2 hp F hF
  refine ⟨z, moves_steady hz, fun z' h' => steady_unique hinj (moves_steady hz) h',
    fun o hoS t => ?_⟩
  rw [value_steady]
  exact (abs_re_exp_le _ _).trans (ho o hoS)

end Leaf

lemma inRanges_modify {p : List ℝ} {Is : List (Interval ℚ)} (hp : InRanges p Is) (j : ℕ) (m : ℚ) :
    InRanges p (Is.modify j fun I => ⟨I.lo, m⟩) ∨ InRanges p (Is.modify j fun I => ⟨m, I.hi⟩) := by
  unfold InRanges at *
  induction hp generalizing j with
  | nil => left; cases j <;> simp
  | @cons x I p Is hx hp ih =>
    cases j with
    | zero =>
      simp only [List.modify_zero_cons]
      rcases le_total x m with h | h
      · exact Or.inl (.cons ⟨hx.1, h⟩ hp)
      · exact Or.inr (.cons ⟨h, hx.2⟩ hp)
    | succ j =>
      simp only [List.modify_succ_cons]
      rcases ih j with h | h
      · exact Or.inl (.cons hx h)
      · exact Or.inr (.cons hx h)

/-- **Limits over a whole band.** If the box is covered, then for every frequency `ω` of its range
and all uncertain values `p` in their ranges, each load has exactly one steady motion, and every
output stays within its limit at every time. No frequency is sampled. -/
theorem Covered.good {S : System n} {Z : ZSystem n} {b : Box} (hZ : Z.ok S = true)
    (hc : Covered S Z b) {ω : ℝ} (h1 : (b.om.lo : ℝ) ≤ ω) (h2 : ω ≤ b.om.hi) {p : List ℝ}
    (hp : InRanges p b.ps) : S.Good (S.at p) ω := by
  induction hc with
  | leaf b l h => exact leafOk_spec hZ h h1 h2 hp
  | cutFreq b m _ _ ih₁ ih₂ =>
    rcases le_total ω m with h | h
    · exact ih₁ h1 h hp
    · exact ih₂ h h2 hp
  | cutPar b j m _ _ ih₁ ih₂ =>
    rcases inRanges_modify hp j m with h | h
    · exact ih₁ h1 h2 h
    · exact ih₂ h1 h2 h

/-! ### Other motions under the same load -/

/-- **Any other motion comes no further from the steady one.** Two motions of a machine under the
same load differ by a free vibration. With symmetric mass and stiffness and a damping that takes
energy out, the energy of this difference never grows. -/
theorem Moves.energy_sub {V : LinearVibration (Fin n) ℝ} (hM : V.Mᵀ = V.M) (hK : V.Kᵀ = V.K)
    (hC : ∀ w, 0 ≤ quadForm V.C w) {f : ℝ → Fin n → ℝ} {x v a x' v' a' : ℝ → Fin n → ℝ}
    (h : Moves V f x v a) (h' : Moves V f x' v' a') :
    Antitone fun t => V.energy (x' t - x t) (v' t - v t) := by
  refine LinearVibration.energy_antitone hM hK hC (x := fun t => x' t - x t)
    (v := fun t => v' t - v t) fun t => ⟨(h' t).1.sub (h t).1, a' t - a t,
      (h' t).2.1.sub (h t).2.1, ?_⟩
  have e := (h t).2.2
  have e' := (h' t).2.2
  simp only [Matrix.mulVec_sub]
  linear_combination e' - e

end Response

end Englib
