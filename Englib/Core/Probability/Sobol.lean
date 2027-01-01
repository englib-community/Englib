/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Probability.Sobol.Defs
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sobol' indices of polynomial models with uniform inputs

Which uncertain input of a model matters, and which can be fixed? For inputs that are independent
and uniformly distributed on ranges, and a polynomial model, the mean and the variance of the
model, and the variance that a set of inputs explains, are rational numbers
(`Englib.Core.Probability.Sobol.Defs`). This file proves that they are the integrals they stand
for over the product of the input distributions (`integral_model`, `integral_known`,
`explained_eq_variance`): the variance of the conditional mean.

The theory is that of variance-based sensitivity analysis (I. M. Sobol', *Math. Comput.
Simulation* 55, 2001; A. Saltelli et al., *Global Sensitivity Analysis: The Primer*, 2008). It does
not cover: inputs that depend on each other; other distributions; models that are not polynomials
(a fitted surrogate carries its own error, which is not counted here).

## Field

490511 (Uncertainty quantification).

## Summary

- Contents: exact mean, variance and Sobol' indices of polynomial models with uniform inputs
- Results: **the rational formulas are the integrals over the input distributions**
-/

@[expose] public section

namespace Englib.Sobol

open MeasureTheory

/-- The uniform distribution on the range. -/
noncomputable def Input.measure (u : Input) : Measure ℝ :=
  (ENNReal.ofReal ((u.hi : ℝ) - u.lo))⁻¹ • volume.restrict (Set.Ioc (u.lo : ℝ) u.hi)

lemma Input.isProbability (u : Input) (h : u.lo < u.hi) : IsProbabilityMeasure u.measure := by
  have h' : (0 : ℝ) < u.hi - u.lo := sub_pos.2 (by exact_mod_cast h)
  refine ⟨?_⟩
  rw [Input.measure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using h') ENNReal.ofReal_ne_top

lemma Input.integral_pow (u : Input) (h : u.lo < u.hi) (k : ℕ) :
    ∫ x, x ^ k ∂u.measure = (u.moment k : ℝ) := by
  have h' : (u.lo : ℝ) < u.hi := by exact_mod_cast h
  have hd : (u.hi : ℝ) - u.lo ≠ 0 := (sub_pos.2 h').ne'
  rw [Input.measure, integral_smul_measure, ← intervalIntegral.integral_of_le h'.le,
    _root_.integral_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.2 h').le,
    smul_eq_mul, Input.moment]
  push_cast
  field_simp

lemma Input.integrable_pow (u : Input) (h : u.lo < u.hi) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) u.measure := by
  have h' : (0 : ℝ) < u.hi - u.lo := sub_pos.2 (by exact_mod_cast h)
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simpa using h'))
  exact ((continuous_pow k).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

variable (n : ℕ) (u : ℕ → Input)

/-- The joint distribution of the inputs. -/
noncomputable def joint : Measure (Fin n → ℝ) := Measure.pi fun i => (u i).measure

/-- The value of the model at given inputs. -/
noncomputable def eval (f : Model) (x : Fin n → ℝ) : ℝ :=
  (f.map fun t => (t.1 : ℝ) * ∏ i, x i ^ t.2.getD i 0).sum

/-- The mean of the model over the inputs outside `S`, with those in `S` known (from `x`). -/
noncomputable def known (f : Model) (S : ℕ → Bool) (x : Fin n → ℝ) : ℝ :=
  ∫ y, eval n f (fun i => if S i then x i else y i) ∂joint n u

variable {n u}

lemma prodList_concat (l : List ℚ) (a : ℚ) : prodList (l ++ [a]) = prodList l * a := by
  induction l with
  | nil => simp [prodList]
  | cons b l ih =>
    change b * prodList (l ++ [a]) = b * prodList l * a
    rw [ih, mul_assoc]

lemma cast_prodList (g : ℕ → ℚ) :
    (prodList ((List.range n).map g) : ℝ) = ∏ i : Fin n, (g i : ℝ) := by
  induction n with
  | zero => simp [prodList]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, prodList_concat,
      Fin.prod_univ_castSucc, Rat.cast_mul, ih]
    simp

lemma integrable_list {α : Type*} [MeasurableSpace α] {μ : Measure α} {β : Type*}
    (l : List β) (g : β → α → ℝ) (h : ∀ b ∈ l, Integrable (g b) μ) :
    Integrable (fun x => (l.map fun b => g b x).sum) μ ∧
      ∫ x, (l.map fun b => g b x).sum ∂μ = (l.map fun b => ∫ x, g b x ∂μ).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h b List.mem_cons_self
    obtain ⟨hi, he⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hb.add hi, by rw [integral_add hb hi, he]⟩

variable (hu : ∀ i < n, (u i).lo < (u i).hi)
include hu

lemma sigma (i : Fin n) : IsProbabilityMeasure (u i).measure := (u i).isProbability (hu i i.isLt)

/-- A product of functions of single inputs integrates to the product of the integrals. -/
lemma integral_monomial (k : Fin n → ℕ) (c : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ => ∏ i, c i * x i ^ k i) (joint n u) ∧
      ∫ x, ∏ i, c i * x i ^ k i ∂joint n u = ∏ i, c i * ((u i).moment (k i) : ℝ) := by
  have := sigma hu
  refine ⟨Integrable.fintype_prod (f := fun i x => c i * x ^ k i) fun i =>
    ((u i).integrable_pow (hu i i.isLt) (k i)).const_mul _, ?_⟩
  rw [joint, integral_fintype_prod_eq_prod (fun i x => c i * x ^ k i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [integral_const_mul, (u i).integral_pow (hu i i.isLt)]

/-! ### Only the inputs that a term uses count -/

omit hu in
lemma prodList_filter (g : ℕ → ℚ) (p : ℕ → Bool) (l : List ℕ)
    (h : ∀ i ∈ l, p i = false → g i = 1) :
    prodList ((l.filter p).map g) = prodList (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    cases hp : p a with
    | false =>
      have h1 := h a List.mem_cons_self hp
      rw [List.filter_cons_of_neg (by simp [hp]), ih', List.map_cons, h1]
      exact (one_mul _).symm
    | true =>
      rw [List.filter_cons_of_pos hp]
      exact congrArg (g a * ·) ih'

lemma moment_zero {i : ℕ} (hi : i < n) : (u i).moment 0 = 1 := by
  have hne : (u i).hi - (u i).lo ≠ 0 := (sub_pos.2 (hu i hi)).ne'
  simp [Input.moment, hne]

lemma termMean_eq (e : List ℕ) :
    termMean n u e = prodList ((List.range n).map fun i => (u i).moment (e.getD i 0)) := by
  refine prodList_filter _ _ _ fun i hi h => ?_
  rw [bne_eq_false_iff_eq] at h
  rw [h, moment_zero hu (List.mem_range.1 hi)]

lemma pairPart_eq (S : ℕ → Bool) (e e' : List ℕ) :
    pairPart n u S e e' = prodList ((List.range n).map fun i =>
      if S i then (u i).moment (e.getD i 0 + e'.getD i 0)
      else (u i).moment (e.getD i 0) * (u i).moment (e'.getD i 0)) := by
  refine prodList_filter _ _ _ fun i hi h => ?_
  rw [Bool.or_eq_false_iff, bne_eq_false_iff_eq, bne_eq_false_iff_eq] at h
  have h0 := moment_zero hu (List.mem_range.1 hi)
  simp only [h.1, h.2, Nat.add_zero, h0, mul_one, ite_self]

omit hu in
lemma not_sharesFrom {S : ℕ → Bool} : ∀ (k : ℕ) (e e' : List ℕ), sharesFrom S k e e' = false →
    ∀ i, S (k + i) = true → e.getD i 0 = 0 ∨ e'.getD i 0 = 0
  | _, [], _, _, i, _ => Or.inl (by simp)
  | _, _ :: _, [], _, i, _ => Or.inr (by simp)
  | k, a :: l, b :: m, h, i, hS => by
    rw [sharesFrom, Bool.or_eq_false_iff] at h
    cases i with
    | zero =>
      have h1 := h.1
      rw [show S k = true from hS, Bool.and_true, Bool.and_eq_false_iff,
        bne_eq_false_iff_eq, bne_eq_false_iff_eq] at h1
      simpa using h1
    | succ i =>
      have := not_sharesFrom (k + 1) l m h.2 i (by rwa [show k + 1 + i = k + (i + 1) by omega])
      simpa using this

/-- Two terms that share no input of `S` give the product of their means. -/
lemma pairPart_of_not_shares {S : ℕ → Bool} {e e' : List ℕ} (h : sharesFrom S 0 e e' = false) :
    pairPart n u S e e' = termMean n u e * termMean n u e' := by
  have prod_mul : ∀ (a b : ℕ → ℚ) (l : List ℕ), prodList (l.map fun i => a i * b i) =
      prodList (l.map a) * prodList (l.map b) := fun a b l => by
    induction l with
    | nil => simp [prodList]
    | cons c l ih =>
      change a c * b c * prodList (l.map fun i => a i * b i) =
        a c * prodList (l.map a) * (b c * prodList (l.map b))
      rw [ih]; ring
  rw [pairPart_eq hu, termMean_eq hu, termMean_eq hu, ← prod_mul]
  refine congrArg prodList (List.map_congr_left fun i hi => ?_)
  split
  case isFalse => rfl
  case isTrue hS =>
    have h0 := moment_zero hu (List.mem_range.1 hi)
    rcases not_sharesFrom 0 e e' h i (by rwa [Nat.zero_add]) with h | h
    · simp only [h, Nat.zero_add, h0, one_mul]
    · simp only [h, Nat.add_zero, h0, mul_one]

/-- The explained variance as the mean of the square minus the square of the mean. -/
lemma explained_formula (f : Model) (S : ℕ → Bool) :
    explained n u f S = (f.map fun t => (f.map fun t' =>
      t.1 * t'.1 * pairPart n u S t.2 t'.2).sum).sum - mean n u f ^ 2 := by
  have term : ∀ t t' : ℚ × List ℕ,
      (if sharesFrom S 0 t.2 t'.2 then
        t.1 * t'.1 * (pairPart n u S t.2 t'.2 - termMean n u t.2 * termMean n u t'.2) else 0) =
      t.1 * t'.1 * pairPart n u S t.2 t'.2 -
        (t.1 * termMean n u t.2) * (t'.1 * termMean n u t'.2) := fun t t' => by
    split
    case isTrue => ring
    case isFalse h =>
      rw [pairPart_of_not_shares hu (Bool.not_eq_true _ ▸ h)]; ring
  have sum_sub : ∀ (a b : ℚ × List ℕ → ℚ) (l : Model),
      (l.map fun t => a t - b t).sum = (l.map a).sum - (l.map b).sum := fun a b l => by
    induction l with
    | nil => simp
    | cons c l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  unfold explained mean
  simp only [List.map_map, Function.comp_def, term, sum_sub, pow_two, List.sum_map_mul_left,
    List.sum_map_mul_right]

/-- The formula for the mean is the integral of the model. -/
theorem integral_model (f : Model) : ∫ x, eval n f x ∂joint n u = (mean n u f : ℝ) := by
  have h := fun t : ℚ × List ℕ => integral_monomial hu (fun i => t.2.getD i 0) fun _ => 1
  simp only [one_mul] at h
  unfold eval mean
  simp only [termMean_eq hu]
  rw [(integrable_list f _ fun t _ => (h t).1.const_mul _).2, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply, integral_const_mul, (h t).2, Rat.cast_mul,
    cast_prodList fun i => (u i).moment (t.2.getD i 0)]

/-- The mean with the inputs of `S` known is again a polynomial. -/
lemma known_eq (f : Model) (S : ℕ → Bool) (x : Fin n → ℝ) :
    known n u f S x = (f.map fun t => (t.1 : ℝ) * ∏ i : Fin n,
      if S i then x i ^ t.2.getD i 0 else ((u i).moment (t.2.getD i 0) : ℝ)).sum := by
  have h := fun t : ℚ × List ℕ => integral_monomial hu
    (fun i => if S i then 0 else t.2.getD i 0) fun i => if S i then x i ^ t.2.getD i 0 else 1
  have split : ∀ (t : ℚ × List ℕ) (y : Fin n → ℝ),
      (∏ i : Fin n, (if S i then x i else y i) ^ t.2.getD i 0) =
        ∏ i : Fin n, (if S i then x i ^ t.2.getD i 0 else 1) *
          y i ^ (if S i then 0 else t.2.getD i 0) := fun t y =>
    Finset.prod_congr rfl fun i _ => by split <;> simp
  unfold known eval
  simp only [split]
  rw [(integrable_list f _ fun t _ => (h t).1.const_mul _).2]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [integral_const_mul, (h t).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split
  · have := sigma hu i
    rw [← (u i).integral_pow (hu i i.isLt)]
    simp
  · simp

/-- The formula for the explained variance: the variance of the mean with the inputs of `S`
known. -/
theorem explained_eq_variance (f : Model) (S : ℕ → Bool) :
    ∫ x, (known n u f S x - mean n u f) ^ 2 ∂joint n u = (explained n u f S : ℝ) := by
  have := sigma hu
  have : IsProbabilityMeasure (joint n u) := by unfold joint; infer_instance
  -- the product of two terms of the mean with `S` known, as a product over the inputs
  let g : ℚ × List ℕ → Fin n → ℝ → ℝ := fun t i y =>
    if S i then y ^ t.2.getD i 0 else ((u i).moment (t.2.getD i 0) : ℝ)
  have pair : ∀ t t' : ℚ × List ℕ,
      Integrable (fun x : Fin n → ℝ => ∏ i, g t i (x i) * g t' i (x i)) (joint n u) ∧
        ∫ x, ∏ i, g t i (x i) * g t' i (x i) ∂joint n u =
          (pairPart n u S t.2 t'.2 : ℝ) := by
    intro t t'
    have h := integral_monomial hu
      (fun i => if S i then t.2.getD i 0 + t'.2.getD i 0 else 0)
      fun i => if S i then 1 else
        ((u i).moment (t.2.getD i 0) : ℝ) * (u i).moment (t'.2.getD i 0)
    have eq : ∀ x : Fin n → ℝ, (∏ i, g t i (x i) * g t' i (x i)) =
        ∏ i : Fin n, (if S i then 1 else
          ((u i).moment (t.2.getD i 0) : ℝ) * (u i).moment (t'.2.getD i 0)) *
            x i ^ (if S i then t.2.getD i 0 + t'.2.getD i 0 else 0) := fun x =>
      Finset.prod_congr rfl fun i _ => by
        simp only [g]; split <;> simp [pow_add]
    simp only [eq]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [pairPart_eq hu, cast_prodList]
    refine Finset.prod_congr rfl fun i _ => ?_
    split
    · rw [one_mul]
    · have := sigma hu i
      have h0 : (u i).moment 0 = 1 := by
        have hne : (u i).hi - (u i).lo ≠ 0 := (sub_pos.2 (hu i i.isLt)).ne'
        simp [Input.moment, hne]
      rw [h0, Rat.cast_one, mul_one, Rat.cast_mul]
  have hk : ∀ x, known n u f S x = (f.map fun t => (t.1 : ℝ) * ∏ i, g t i (x i)).sum :=
    known_eq hu f S
  have sq : ∀ x, known n u f S x ^ 2 = (f.map fun t => (f.map fun t' =>
      (t.1 : ℝ) * t'.1 * ∏ i, g t i (x i) * g t' i (x i)).sum).sum := fun x => by
    rw [hk, pow_two, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t' _ => ?_)
    rw [Finset.prod_mul_distrib]
    ring
  have inner := fun t : ℚ × List ℕ => integrable_list (μ := joint n u) f
    (fun t' x => (t.1 : ℝ) * t'.1 * ∏ i, g t i (x i) * g t' i (x i))
    fun t' _ => (pair t t').1.const_mul _
  have outer := integrable_list f _ fun t _ => (inner t).1
  have int_sq : Integrable (fun x => known n u f S x ^ 2) (joint n u) := by
    simp only [sq]; exact outer.1
  have val_sq : ∫ x, known n u f S x ^ 2 ∂joint n u =
      ((f.map fun t => (f.map fun t' => t.1 * t'.1 * pairPart n u S t.2 t'.2).sum).sum : ℚ) := by
    simp only [sq]
    rw [outer.2, Rat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [(inner t).2, Function.comp_apply, Rat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t' _ => ?_)
    rw [integral_const_mul, (pair t t').2]
    simp
  have term := fun t : ℚ × List ℕ =>
    integral_monomial hu (fun i => if S i then t.2.getD i 0 else 0)
      fun i => if S i then 1 else ((u i).moment (t.2.getD i 0) : ℝ)
  have one : ∀ (t : ℚ × List ℕ) (x : Fin n → ℝ), (∏ i, g t i (x i)) =
      ∏ i : Fin n, (if S i then 1 else ((u i).moment (t.2.getD i 0) : ℝ)) *
        x i ^ (if S i then t.2.getD i 0 else 0) := fun t x =>
    Finset.prod_congr rfl fun i _ => by simp only [g]; split <;> simp
  have lin := integrable_list (μ := joint n u) f
    (fun t x => (t.1 : ℝ) * ∏ i, g t i (x i))
    fun t _ => by simp only [one]; exact (term t).1.const_mul _
  have int_k : Integrable (known n u f S) (joint n u) := by
    rw [show known n u f S = _ from funext hk]; exact lin.1
  have val_k : ∫ x, known n u f S x ∂joint n u = (mean n u f : ℝ) := by
    rw [show known n u f S = _ from funext hk, lin.2, mean]
    simp only [termMean_eq hu]
    rw [Rat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [integral_const_mul, Function.comp_apply, Rat.cast_mul,
      cast_prodList fun i => (u i).moment (t.2.getD i 0)]
    congr 1
    simp only [one]
    rw [(term t).2]
    refine Finset.prod_congr rfl fun i _ => ?_
    split
    · rw [one_mul]
    · have h0 : (u i).moment 0 = 1 := by
        have hne : (u i).hi - (u i).lo ≠ 0 := (sub_pos.2 (hu i i.isLt)).ne'
        simp [Input.moment, hne]
      rw [h0, Rat.cast_one, mul_one]
  have expand : ∀ x, (known n u f S x - mean n u f) ^ 2 =
      known n u f S x ^ 2 - 2 * mean n u f * known n u f S x + (mean n u f : ℝ) ^ 2 :=
    fun x => by ring
  simp only [expand]
  rw [integral_add (int_sq.sub' (int_k.const_mul _)) (integrable_const _),
    integral_sub int_sq (int_k.const_mul _), integral_const_mul, val_sq, val_k, integral_const,
    probReal_univ, one_smul, explained_formula hu, Rat.cast_sub, Rat.cast_pow]
  ring

/-- The formula for the variance is the variance of the model. -/
theorem variance_eq_integral (f : Model) :
    ∫ x, (eval n f x - mean n u f) ^ 2 ∂joint n u = (variance n u f : ℝ) := by
  rw [variance, ← explained_eq_variance hu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have := sigma hu
  have : IsProbabilityMeasure (joint n u) := by unfold joint; infer_instance
  simp [known, integral_const, probReal_univ]

end Englib.Sobol
