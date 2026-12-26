/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.ExpInt
public import Englib.Core.Statistics.Smoothing.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Randomized smoothing: a radius from the answers to noisy inputs

A classifier `f` of any kind is asked many times about an input `x` with Gaussian noise added,
`x + σ z`. If the answer is `A` with a probability at least `Φ(c)`, then for each shift `δ` of the
input it is `A` with a probability at least `Φ(c − ‖δ‖ / σ)`: above a half when `‖δ‖ < σ c`. So the
*smoothed* classifier, which gives the most frequent answer, keeps its answer within that radius.
Nothing is asked of `f` but to be measurable: its size does not matter.

**The proof.** The standard Gaussian is the same in all directions, so only the coordinate along `δ`
matters. In one dimension, among the sets of a given probability, a half-line loses the most when
the Gaussian is shifted (the Neyman–Pearson lemma). It is used in a linear form
(`gaussianReal_shift_ge`), which holds for each value of the other coordinates, and so on average.

## Main definitions

* `Smoothing.Phi`: the distribution function of the standard normal variable.
* `Smoothing.PhiUp`: a fraction above it, that a checker computes.
* `Smoothing.prob`: how often a classifier gives an answer to noisy copies of an input.

## Main statements

* `Smoothing.gaussianReal_shift_ge`: the inequality in one dimension, for any measurable set.
* `Smoothing.stdGaussian_shift_ge`: **a set of probability at least `Φ(c)` has a probability at
  least `Φ(c − ‖v‖)` when the standard Gaussian is shifted by `v`**, in any finite dimension.
* `Smoothing.half_lt_prob`: **the radius within which the most frequent answer cannot change**.
* `Smoothing.Phi_le_PhiUp`: `Φ` is at most the fraction computed.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, <https://arxiv.org/abs/1902.02918>, Theorem 1.

## Tags

randomized smoothing, Gaussian noise, Neyman-Pearson lemma, robustness, classifier

## Summary

- Contents: the probability of a set under a Gaussian and under the same Gaussian shifted, in any
  finite dimension
- Results: **an answer given often enough to noisy inputs stays the most frequent within a radius**
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Englib

namespace Smoothing

/-- `Φ(c)`: the probability that a standard normal variable is at most `c`. -/
noncomputable def Phi (c : ℝ) : ℝ := (gaussianReal 0 1).real (Iic c)

/-- Shifting the Gaussian shifts the half-line. -/
lemma gaussianReal_Iic (r c : ℝ) : (gaussianReal r 1).real (Iic c) = Phi (c - r) := by
  have h : gaussianReal r 1 = (gaussianReal 0 1).map (· + r) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [h, Phi, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext x
  simp [le_sub_iff_add_le]

/-- The ratio of the densities of the shifted and of the standard Gaussian. -/
lemma pdf_shift (r x : ℝ) : gaussianPDFReal r 1 x =
    Real.exp (r * x - r ^ 2 / 2) * gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- **A half-line loses the most, in a linear form**: for any measurable set `S`, a shift `r ≥ 0`
and any `c`, with `k` the ratio of the densities at `c`. -/
theorem gaussianReal_shift_ge {r : ℝ} (hr : 0 ≤ r) (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Phi (c - r) + Real.exp (r * c - r ^ 2 / 2) * ((gaussianReal 0 1).real S - Phi c) ≤
      (gaussianReal r 1).real S := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have key : ∀ (m : ℝ) (T : Set ℝ), MeasurableSet T →
      (gaussianReal m 1).real T = ∫ x, T.indicator (gaussianPDFReal m 1) x := fun m T hT => by
    rw [measureReal_def, gaussianReal_apply_eq_integral m hv, integral_indicator hT,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg m 1 x)]
  have int : ∀ (m : ℝ) (T : Set ℝ), MeasurableSet T →
      Integrable (T.indicator (gaussianPDFReal m 1)) := fun m T hT =>
    (integrable_gaussianPDFReal m 1).indicator hT
  set k := Real.exp (r * c - r ^ 2 / 2) with hk
  have hI := measurableSet_Iic (a := c)
  rw [← gaussianReal_Iic r c, Phi, key r S hS, key r _ hI, key 0 S hS, key 0 _ hI]
  have hnn : 0 ≤ ∫ x, ((S.indicator (gaussianPDFReal r 1) x -
      (Iic c).indicator (gaussianPDFReal r 1) x) -
        k * (S.indicator (gaussianPDFReal 0 1) x - (Iic c).indicator (gaussianPDFReal 0 1) x)) := by
    refine integral_nonneg fun x => ?_
    have hp := gaussianPDFReal_nonneg 0 1 x
    have hx := pdf_shift r x
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ Iic c <;> simp only [h1, h2, indicator_of_mem,
      indicator_of_notMem, not_false_eq_true, Pi.zero_apply]
    · simp
    · -- in `S`, above `c`: the ratio is at least `k`
      have : k ≤ Real.exp (r * x - r ^ 2 / 2) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (not_le.1 h2).le hr])
      rw [hx]; nlinarith [mul_le_mul_of_nonneg_right this hp]
    · have : Real.exp (r * x - r ^ 2 / 2) ≤ k :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (mem_Iic.1 h2) hr])
      rw [hx]; nlinarith [mul_le_mul_of_nonneg_right this hp]
    · simp
  have s : ∀ m, Integrable fun x => S.indicator (gaussianPDFReal m 1) x -
      (Iic c).indicator (gaussianPDFReal m 1) x := fun m => (int m S hS).sub (int m _ hI)
  rw [integral_sub (s r) ((s 0).const_mul k), integral_sub (int r S hS) (int r _ hI),
    integral_const_mul, integral_sub (int 0 S hS) (int 0 _ hI)] at hnn
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A set of probability at least `Φ(c)` keeps a probability at least `Φ(c − ‖v‖)`** when the
standard Gaussian of any finite dimension is shifted by `v`. -/
theorem stdGaussian_shift_ge {S : Set E} (hS : MeasurableSet S) {c : ℝ}
    (hc : Phi c ≤ (stdGaussian E).real S) (v : E) :
    Phi (c - ‖v‖) ≤ (stdGaussian E).real {z | z + v ∈ S} := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hc
  -- an orthonormal basis whose first vector is along `v`
  have hnt : Nontrivial E := ⟨v, 0, hv⟩
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := norm_smul_inv_norm hv
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin (n + 1)) (by simp [hn]) (v := fun _ => ‖v‖⁻¹ • v) (s := {0}) (by
      refine ⟨fun i => hu, fun i j hij => ?_⟩
      exact absurd (Subsingleton.elim i j) hij)
  have hb0 : v = ‖v‖ • b 0 := by
    rw [hb 0 (by simp), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  set r := ‖v‖ with hr
  -- the Gaussian as the first coordinate and the others
  let g : ℝ × (Fin n → ℝ) → E := fun p => p.1 • b 0 + ∑ i, p.2 i • b i.succ
  have hg : Measurable g := by fun_prop
  have hlaw : stdGaussian E =
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map g := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    rw [← hp.map_eq, Measure.map_map hg hp.measurable]
    congr 1
    funext x
    simp only [Function.comp_apply, g, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_zero]
    rfl
  -- the sections of `S`
  have hsec : ∀ y, MeasurableSet {x : ℝ | g (x, y) ∈ S} := fun y =>
    (hg.comp measurable_prodMk_right) hS
  have hval : ∀ m : ℝ, (((gaussianReal m 1).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map g).real S =
      ∫ y, (gaussianReal m 1).real {x | g (x, y) ∈ S}
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := fun m => by
    rw [map_measureReal_apply hg hS, measureReal_def, Measure.prod_apply_symm (hg hS),
      ← integral_toReal]
    · rfl
    · exact (measurable_measure_prodMk_right (hg hS)).aemeasurable
    · exact Filter.Eventually.of_forall fun y => measure_lt_top _ _
  have hshift : (stdGaussian E).real {z | z + v ∈ S} =
      ∫ y, (gaussianReal r 1).real {x | g (x, y) ∈ S}
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    have hSv : MeasurableSet {z | z + v ∈ S} := measurable_add_const v hS
    rw [← hval r, hlaw, map_measureReal_apply hg hSv, map_measureReal_apply hg hS]
    have hm : gaussianReal r 1 = (gaussianReal 0 1).map (· + r) := by
      rw [gaussianReal_map_add_const, zero_add]
    have hprod : (gaussianReal r 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
          (Prod.map (· + r) id) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, ← hm]
    rw [hprod, map_measureReal_apply (by fun_prop) (hg hS)]
    congr 1
    ext p
    simp only [mem_preimage, mem_ofPred_eq, Prod.map, id_eq, g]
    conv_lhs => rw [hb0]
    rw [add_smul]
    constructor <;> intro h <;> convert h using 1 <;> abel
  -- average the inequality in one dimension
  have hInt : ∀ m : ℝ, Integrable (fun y => (gaussianReal m 1).real {x | g (x, y) ∈ S})
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := fun m => by
    refine Integrable.of_bound (C := 1)
      (measurable_measure_prodMk_right (hg hS)).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [hshift]
  have h1 : ∫ y, (Phi (c - r) + Real.exp (r * c - r ^ 2 / 2) *
      ((gaussianReal 0 1).real {x | g (x, y) ∈ S} - Phi c))
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      ∫ y, (gaussianReal r 1).real {x | g (x, y) ∈ S}
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    integral_mono ((integrable_const _).add (((hInt 0).sub (integrable_const _)).const_mul _))
      (hInt r) fun y => gaussianReal_shift_ge (norm_nonneg v) c (hsec y)
  refine le_trans ?_ h1
  have hs : Integrable (fun y => (gaussianReal 0 1).real {x | g (x, y) ∈ S} - Phi c)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := (hInt 0).sub (integrable_const _)
  rw [integral_add (integrable_const _) (hs.const_mul _),
    integral_const_mul, integral_sub (hInt 0) (integrable_const _), ← hval 0, ← hlaw]
  simp only [integral_const, probReal_univ, one_smul]
  have := mul_nonneg (Real.exp_pos (r * c - r ^ 2 / 2)).le (sub_nonneg.2 hc)
  linarith

/-! ### Values of `Φ` -/

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have h1 : (gaussianReal 0 1).real (Iic (0 : ℝ)) = (gaussianReal 0 1).real (Ici (0 : ℝ)) := by
    have hm : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← hm]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x; simp
  have h2 : (gaussianReal 0 1).real (Ici (0 : ℝ)) = (gaussianReal 0 1).real (Ioi (0 : ℝ)) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]
  have h3 := probReal_add_probReal_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, ← h2, ← h1] at h3
  unfold Phi
  linarith

/-- `Φ` is an integral of the density, from its value `1/2` at 0. -/
lemma Phi_eq {c : ℝ} (hc : 0 ≤ c) : Phi c = 1 / 2 + ∫ x in (0 : ℝ)..c, gaussianPDFReal 0 1 x := by
  have h : Iic c = Iic 0 ∪ Ioc 0 c := (Iic_union_Ioc_eq_Iic hc).symm
  have hd : Disjoint (Iic (0 : ℝ)) (Ioc 0 c) := Iic_disjoint_Ioc le_rfl
  rw [← Phi_zero, Phi, Phi, h, measureReal_union hd measurableSet_Ioc,
    intervalIntegral.integral_of_le hc]
  congr 1
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]

lemma half_lt_Phi {c : ℝ} (hc : 0 < c) : 1 / 2 < Phi c := by
  rw [Phi_eq hc.le]
  have : 0 < ∫ x in (0 : ℝ)..c, gaussianPDFReal 0 1 x :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
      (fun x => gaussianPDFReal_pos 0 1 x one_ne_zero) hc
  linarith

/-- **The density over a cell**, `h` wide around `m`: its integral is at most
`φ(m) (h + m² h³ / 12)`. -/
lemma cell_le {m h : ℝ} (hh : 0 ≤ h) (hm : |m| * (h / 2) ≤ 1) :
    ∫ x in (m - h / 2)..(m + h / 2), Real.exp (-(x ^ 2 / 2)) ≤
      Real.exp (-(m ^ 2 / 2)) * (h + m ^ 2 * h ^ 3 / 12) := by
  have hle : m - h / 2 ≤ m + h / 2 := by linarith
  have h1 : ∫ x in (m - h / 2)..(m + h / 2), Real.exp (-(x ^ 2 / 2)) ≤
      ∫ x in (m - h / 2)..(m + h / 2),
        Real.exp (-(m ^ 2 / 2)) * (1 - m * (x - m) + m ^ 2 * (x - m) ^ 2) := by
    refine intervalIntegral.integral_mono_on hle
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have hx' : |x - m| ≤ h / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd : |-(m * (x - m))| ≤ 1 := by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul_of_nonneg_left hx' (abs_nonneg m)).trans hm
    have hb := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hd)).2
    have e : Real.exp (-(x ^ 2 / 2)) = Real.exp (-(m ^ 2 / 2)) *
        (Real.exp (-(m * (x - m))) * Real.exp (-((x - m) ^ 2 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h2 : Real.exp (-((x - m) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - m)])
    calc Real.exp (-(m * (x - m))) * Real.exp (-((x - m) ^ 2 / 2))
        ≤ Real.exp (-(m * (x - m))) * 1 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ 1 - m * (x - m) + m ^ 2 * (x - m) ^ 2 := by nlinarith
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hs : ∫ x in (m - h / 2)..(m + h / 2), (1 - m * (x - m) + m ^ 2 * (x - m) ^ 2) =
      ∫ u in (-(h / 2))..(h / 2), (1 - m * u + m ^ 2 * u ^ 2) := by
    have := intervalIntegral.integral_comp_sub_right (a := m - h / 2) (b := m + h / 2)
      (fun u => 1 - m * u + m ^ 2 * u ^ 2) m
    rw [this]; congr 1 <;> ring
  rw [hs]
  have hd : ∀ u ∈ uIcc (-(h / 2)) (h / 2),
      HasDerivAt (fun u => u - m * u ^ 2 / 2 + m ^ 2 * u ^ 3 / 3)
        (1 - m * u + m ^ 2 * u ^ 2) u := by
    intro u _
    have a1 := ((hasDerivAt_pow 2 u).const_mul m).div_const 2
    have a2 := ((hasDerivAt_pow 3 u).const_mul (m ^ 2)).div_const 3
    refine (((hasDerivAt_id u).sub a1).add a2).congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma le_invSqrtTwoPi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (invSqrtTwoPi : ℝ) := by
  have hq : (0 : ℝ) < invSqrtTwoPi := by norm_num [invSqrtTwoPi]
  rw [inv_le_comm₀ (Real.sqrt_pos.2 (by positivity)) hq]
  refine Real.le_sqrt_of_sq_le ?_
  have := Real.pi_gt_d20
  have h : ((invSqrtTwoPi : ℚ) : ℝ)⁻¹ ^ 2 ≤ 2 * 3.14159265358979323846 := by
    norm_num [invSqrtTwoPi]
  linarith

lemma le_cellUp {h : ℚ} (hh : 0 ≤ h) (i : ℕ) (hm : ((2 * i + 1 : ℝ) * h / 2) * (h / 2) ≤ 1) :
    ∫ x in (i * h : ℝ)..((i + 1 : ℕ) * h), Real.exp (-(x ^ 2 / 2)) ≤ cellUp h i := by
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have h1 := cell_le (m := (2 * i + 1) * h / 2) (h := h) hh' (by
    rwa [abs_of_nonneg (by positivity)])
  have e1 : (2 * i + 1) * (h : ℝ) / 2 - h / 2 = i * h := by ring
  have e2 : (2 * i + 1) * (h : ℝ) / 2 + h / 2 = (i + 1 : ℕ) * h := by push_cast; ring
  rw [e1, e2] at h1
  refine h1.trans ?_
  set m : ℚ := (2 * i + 1) * h / 2 with hmdef
  have hmc : ((2 * i + 1) * (h : ℝ) / 2) = (m : ℝ) := by rw [hmdef]; push_cast; ring
  rw [hmc]
  have hb := ExpInt.le_expHi (-(m ^ 2 / 2))
  have hpos : (0 : ℝ) ≤ h + (m : ℝ) ^ 2 * (h : ℝ) ^ 3 / 12 := by positivity
  have h2 : Real.exp (-((m : ℝ) ^ 2 / 2)) * (h + (m : ℝ) ^ 2 * (h : ℝ) ^ 3 / 12) ≤
      ((ExpInt.expHi (-(m ^ 2 / 2)) * (h + m ^ 2 * h ^ 3 / 12) : ℚ) : ℝ) := by
    push_cast at hb ⊢
    exact mul_le_mul_of_nonneg_right hb hpos
  refine h2.trans ?_
  have h3 : ∀ v : ℚ, v ≤ (-((-(v * 2 ^ 80)).floor : ℚ)) / 2 ^ 80 := fun v => by
    rw [le_div_iff₀ (by positivity)]
    have := Int.floor_le (-(v * 2 ^ 80))
    have e : ((-(v * 2 ^ 80)).floor : ℚ) = ((⌊-(v * 2 ^ 80)⌋ : ℤ) : ℚ) := rfl
    rw [e]; linarith
  exact Rat.cast_le.2 (h3 _)

lemma le_cellsUp {h : ℚ} (hh : 0 ≤ h) (N : ℕ) (hN : (N : ℝ) * h * h ≤ 2) : ∀ n ≤ N,
    ∫ x in (0 : ℝ)..(n * h), Real.exp (-(x ^ 2 / 2)) ≤ cellsUp h n
  | 0, _ => by simp [cellsUp]
  | n + 1, hn => by
    have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
    have hc : ∀ a b : ℝ, IntervalIntegrable (fun x => Real.exp (-(x ^ 2 / 2))) volume a b :=
      fun a b => Continuous.intervalIntegrable (by fun_prop) a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (n * h)) (hc _ _), cellsUp]
    have h1 := le_cellsUp hh N hN n (by omega)
    have h2 := le_cellUp hh n (by
      have h3 : ((n : ℝ) + 1) ≤ N := by exact_mod_cast hn
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hh' hh')
      nlinarith [mul_nonneg hh' hh'])
    rw [Rat.cast_add]
    exact add_le_add h1 h2

/-- **`Φ(c)` is at most the fraction that the checker computes.** -/
theorem Phi_le_PhiUp {n : ℕ} {c q : ℚ} (h : PhiUp n c = some q) : Phi c ≤ q := by
  unfold PhiUp at h
  split_ifs at h with hc
  obtain ⟨h0, hn, hc2⟩ := hc
  obtain rfl := Option.some.inj h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0' : (0 : ℝ) ≤ c := by exact_mod_cast h0
  have hN : (n : ℝ) * ((c / n : ℚ) : ℝ) * ((c / n : ℚ) : ℝ) ≤ 2 := by
    have : (c : ℝ) ^ 2 ≤ 2 * n := by exact_mod_cast hc2
    push_cast
    have e : (n : ℝ) * (c / n) * (c / n) = c ^ 2 / n := by field_simp
    rw [e, div_le_iff₀ hn']; exact this
  have h1 := le_cellsUp (h := c / n) (div_nonneg h0 (by positivity)) n hN n le_rfl
  have e1 : (n : ℝ) * ((c / n : ℚ) : ℝ) = c := by push_cast; field_simp
  rw [e1] at h1
  rw [Phi_eq h0']
  have e2 : ∫ x in (0 : ℝ)..c, gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [e2]
  have hI : 0 ≤ ∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg h0' fun x _ => (Real.exp_pos _).le
  have hq : (0 : ℝ) ≤ invSqrtTwoPi := by norm_num [invSqrtTwoPi]
  push_cast
  have := mul_le_mul le_invSqrtTwoPi h1 hI hq
  linarith

/-! ### The classifier -/

/-- The probability that `f` answers `a` to the input `x` with the noise `σ z` added, `z` standard
Gaussian. -/
noncomputable def prob {K : Type*} (f : E → K) (σ : ℝ) (x : E) (a : K) : ℝ :=
  (stdGaussian E).real {z | f (x + σ • z) = a}

/-- **The radius of randomized smoothing**: if `f` answers `a` to noisy copies of `x` with a
probability at least `Φ(R / σ)`, then for every input closer to `x` than `R` it answers `a` to noisy
copies with a probability above a half: `a` stays the most frequent answer. -/
theorem half_lt_prob {K : Type*} {f : E → K} {a : K} (hf : MeasurableSet (f ⁻¹' {a})) {σ R : ℝ}
    (hσ : 0 < σ) {x x' : E} (hx : ‖x' - x‖ < R) (hp : Phi (R / σ) ≤ prob f σ x a) :
    1 / 2 < prob f σ x' a := by
  have hS : MeasurableSet {z : E | f (x + σ • z) = a} :=
    (by fun_prop : Measurable fun z : E => x + σ • z) hf
  have h := stdGaussian_shift_ge hS hp (σ⁻¹ • (x' - x))
  have e : {z : E | z + σ⁻¹ • (x' - x) ∈ {z : E | f (x + σ • z) = a}} =
      {z | f (x' + σ • z) = a} := by
    ext z
    have : x + σ • (z + σ⁻¹ • (x' - x)) = x' + σ • z := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; abel
    simp only [mem_ofPred_eq, this]
  rw [e] at h
  refine (half_lt_Phi ?_).trans_le h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), sub_pos, inv_mul_eq_div]
  exact div_lt_div_of_pos_right hx hσ

end Smoothing

end Englib
