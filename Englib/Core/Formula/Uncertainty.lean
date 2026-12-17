/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Uncertainty.Defs
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Formula.MeanValue
public import Mathlib.Probability.Moments.Variance

/-!
# Measurement uncertainty, proved

A measurement result `y = f(x₁, …, xₙ)` is computed from input quantities, each known as an
estimate `x̂ᵢ` with a standard uncertainty `uᵢ`. The *Guide to the Expression of Uncertainty in
Measurement* (GUM, JCGM 100:2008, clause 5.1.2) combines them as `u_c² = Σ cᵢ² uᵢ²`, with the
sensitivity coefficients `cᵢ = ∂f/∂xᵢ` at the estimates, for independent inputs. For a model that
is not linear this is a first-order approximation, and it says nothing when inputs are
correlated. This module proves two statements that need no approximation.

The inputs are random variables `Xᵢ` that stay in a box around the estimates (for example a
rectangular distribution of half-width `aᵢ`, or a reading limited by its instrument), with
`E[(Xᵢ − x̂ᵢ)²] ≤ uᵢ²`.

* **Any correlation** (`msq_le`): if every slope of `f` in input `i` on the box is at most `Lᵢ`
  in size (`Formula.slope`), then `E[(f(X) − f(x̂))²] ≤ (Σ Lᵢ uᵢ)²`. The mean square deviation of
  the result from the value computed at the estimates is bounded, so its standard deviation is at
  most `Σ Lᵢ uᵢ` (`variance_le`). This holds whatever the correlations between inputs and however
  far from linear `f` is on the box.
* **Independent inputs, linear model** (`variance_le_of_linear`): if every slope range is a
  single number `cᵢ` (so `f` is exactly linear on the box) and the inputs are pairwise
  independent, then `Var f(X) ≤ Σ cᵢ² uᵢ²`: the GUM formula, exact.

`Englib.Core.Uncertainty` covers the other view, worst-case tolerance stacks, where nothing is
assumed about how errors are spread.

## Main definitions

* `Uncertainty.absMax`: the largest size of a number in an interval.

## Main statements

* `Uncertainty.sub_eq_sum`: `f(x) − f(c) = Σ σᵢ (xᵢ − cᵢ)` with each `σᵢ` in its slope range.
* `Uncertainty.msq_le`, `Uncertainty.variance_le`: **any correlation**.
* `Uncertainty.variance_le_of_linear`: **independent inputs, linear model**.

## Implementation notes

The inputs are those of the box (indices `0 … n − 1`); the formula's other inputs are held at
the same values for `X` and `x̂`. Each `uᵢ` is positive: an input known exactly is a constant.
That the result is a random variable (measurable) is a hypothesis of `msq_le`: formulas may read
tables, whose measurability is not proved here. Nothing here says that a stated uncertainty fits
a real instrument: that is the evidence the user supplies.

## Tags

uncertainty, GUM, sensitivity coefficient, variance, error propagation

## Summary

- Contents: measurement uncertainty: combining the uncertainties of inputs through a formula
- Results: **the mean square deviation of the result is at most `(Σ Lᵢ uᵢ)²` whatever the
  correlations**; for a linear model with independent inputs, the GUM formula exactly
-/

@[expose] public section

namespace Englib

namespace Uncertainty

open Formula MeasureTheory ProbabilityTheory Finset

/-- The largest size of a number in the interval: `max |lo| |hi|`. -/
def absMax (S : Interval ℚ) : ℚ := max |S.lo| |S.hi|

/-- The checker's `absMaxQ` (over `ℚ`, in `Defs`) is `absMax`. -/
theorem absMaxQ_eq (S : Interval ℚ) :
    absMaxQ S = absMax S := by simp only [absMaxQ, absMax, Rat.abs_eq_abs]

lemma abs_le_absMax {σ : ℝ} {S : Interval ℚ} (h : Interval.Mem σ (toR S)) :
    |σ| ≤ (absMax S : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  simp only [toR] at h1 h2
  simp only [absMax]
  push_cast
  rw [abs_le]
  constructor
  · have := neg_abs_le (S.lo : ℝ)
    have := le_max_left |(S.lo : ℝ)| |(S.hi : ℝ)|
    linarith
  · have := le_abs_self (S.hi : ℝ)
    have := le_max_right |(S.lo : ℝ)| |(S.hi : ℝ)|
    linarith

/-- **The change of a formula between two points of the box, input by input**: `f(x) − f(c) =
Σ σᵢ (xᵢ − cᵢ)`, each `σᵢ` in the slope range of input `i`, when `x` and `c` agree outside the
box. -/
theorem sub_eq_sum {box : Array (Interval ℚ)} {f : Formula} {x c : ℕ → ℝ} (hx : InBox box x)
    (hc : InBox box c) (hout : ∀ j, box.size ≤ j → x j = c j)
    (hs : ∀ j < box.size, (slope box j f).isSome) :
    ∃ σ : ℕ → ℝ, (∀ j < box.size, ∀ S, slope box j f = some S → Interval.Mem (σ j) (toR S)) ∧
      eval x f - eval c f = ∑ j ∈ range box.size, σ j * (x j - c j) := by
  set N := box.size
  have hstep : ∀ j, ∃ σj : ℝ, j < N → (∀ S, slope box j f = some S →
      Interval.Mem σj (toR S)) ∧
      eval (mixN x c (j + 1)) f - eval (mixN x c j) f = σj * (x j - c j) := by
    intro j
    by_cases hj : j < N
    · obtain ⟨S0, hS0⟩ := Option.isSome_iff_exists.1 (hs j hj)
      have h1 : InBox box (Function.update (mixN x c j) j (c j)) := by
        rw [← mixN_self]; exact inBox_mixN hx hc j
      have h2 : InBox box (Function.update (mixN x c j) j (x j)) := by
        rw [← mixN_succ]; exact inBox_mixN hx hc (j + 1)
      obtain ⟨σj, hσj, e⟩ := slope_mem h1 h2 f hS0
      refine ⟨σj, fun _ => ⟨fun S hS => ?_, ?_⟩⟩
      · rw [hS0] at hS; cases hS; exact hσj
      · rw [mixN_succ, ← e]
        congr 1
        rw [← mixN_self]
    · exact ⟨0, fun h => absurd h hj⟩
  choose σ hσ using hstep
  refine ⟨σ, fun j hj => (hσ j hj).1, ?_⟩
  have hxN : mixN x c N = x := by
    funext j
    simp only [mixN]
    split_ifs with hj
    · rfl
    · exact (hout j (not_lt.1 hj)).symm
  have h0 : mixN x c 0 = c := by funext j; simp [mixN]
  have tele : eval (mixN x c N) f - eval (mixN x c 0) f =
      ∑ j ∈ range N, σ j * (x j - c j) := by
    rw [← Finset.sum_range_sub (fun m => eval (mixN x c m) f)]
    exact Finset.sum_congr rfl fun j hj => (hσ j (Finset.mem_range.1 hj)).2
  rwa [hxN, h0] at tele

/-- The size of the change is at most `Σ Lᵢ |xᵢ − cᵢ|`, when `Lᵢ` bounds the slope range. -/
theorem abs_sub_le {box : Array (Interval ℚ)} {f : Formula} {x c : ℕ → ℝ} (hx : InBox box x)
    (hc : InBox box c) (hout : ∀ j, box.size ≤ j → x j = c j)
    (hs : ∀ j < box.size, (slope box j f).isSome) {L : ℕ → ℝ}
    (hL : ∀ j < box.size, ∀ S, slope box j f = some S → (absMax S : ℝ) ≤ L j) :
    |eval x f - eval c f| ≤ ∑ j ∈ range box.size, L j * |x j - c j| := by
  obtain ⟨σ, hσ, e⟩ := sub_eq_sum hx hc hout hs
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (hs j hj')
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_le_absMax (hσ j hj' S hS)).trans (hL j hj' S hS))
    (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A bounded measurable function is integrable for a probability measure. -/
lemma integrable_of_le [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (h : ∀ ω, |g ω| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg C (Filter.Eventually.of_forall fun ω => by simpa using h ω)

/-- `E[|a| |b|] ≤ u v` when `E[a²] ≤ u²`, `E[b²] ≤ v²`, `u, v > 0`, from
`|a| |b| ≤ (t a² + b² / t) / 2` with `t = v / u`. -/
lemma integral_abs_mul_le {a b : Ω → ℝ} {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) (ha2 : Integrable (fun ω => a ω ^ 2) μ) (hb2 : Integrable (fun ω => b ω ^ 2) μ)
    (hab : Integrable (fun ω => |a ω| * |b ω|) μ) (hA : ∫ ω, a ω ^ 2 ∂μ ≤ u ^ 2)
    (hB : ∫ ω, b ω ^ 2 ∂μ ≤ v ^ 2) : ∫ ω, |a ω| * |b ω| ∂μ ≤ u * v := by
  set t := v / u with ht
  have htp : 0 < t := div_pos hv hu
  have pt : ∀ ω, |a ω| * |b ω| ≤ (t * a ω ^ 2 + b ω ^ 2 / t) / 2 := by
    intro ω
    have h := sq_nonneg (t * |a ω| - |b ω|)
    rw [← sq_abs (a ω), ← sq_abs (b ω)]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (t * |a ω| ^ 2 + |b ω| ^ 2 / t) * t = (t * |a ω|) ^ 2 + |b ω| ^ 2 := by
      field_simp
    nlinarith [this, abs_nonneg (a ω), abs_nonneg (b ω)]
  have hint : Integrable (fun ω => (t * a ω ^ 2 + b ω ^ 2 / t) / 2) μ :=
    ((ha2.const_mul t).add (hb2.div_const t)).div_const 2
  calc ∫ ω, |a ω| * |b ω| ∂μ ≤ ∫ ω, (t * a ω ^ 2 + b ω ^ 2 / t) / 2 ∂μ :=
        integral_mono hab hint pt
    _ = (t * ∫ ω, a ω ^ 2 ∂μ + (∫ ω, b ω ^ 2 ∂μ) / t) / 2 := by
        rw [integral_div, integral_add (ha2.const_mul t) (hb2.div_const t), integral_const_mul,
          integral_div]
    _ ≤ (t * u ^ 2 + v ^ 2 / t) / 2 := by gcongr
    _ = u * v := by rw [ht]; field_simp; ring

/-- **Any correlation**: if the inputs stay in the box, agree with the estimates outside it, and
have `E[(Xᵢ − x̂ᵢ)²] ≤ uᵢ²` with `uᵢ > 0`, and `Lᵢ` bounds the slope range of input `i`, then
`E[(f(X) − f(x̂))²] ≤ (Σ Lᵢ uᵢ)²`. -/
theorem msq_le [IsProbabilityMeasure μ] {box : Array (Interval ℚ)} {f : Formula} {xh : ℕ → ℝ}
    (hxh : InBox box xh) {X : ℕ → Ω → ℝ} (hX : ∀ ω, InBox box (fun i => X i ω))
    (hout : ∀ j, box.size ≤ j → ∀ ω, X j ω = xh j) (hXm : ∀ i, Measurable (X i))
    (hY : AEStronglyMeasurable (fun ω => eval (fun i => X i ω) f) μ)
    (hs : ∀ j < box.size, (slope box j f).isSome) {L u : ℕ → ℝ} (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j < box.size, ∀ S, slope box j f = some S → (absMax S : ℝ) ≤ L j)
    (hu : ∀ j < box.size, 0 < u j) (hm : ∀ j < box.size, ∫ ω, (X j ω - xh j) ^ 2 ∂μ ≤ u j ^ 2) :
    ∫ ω, (eval (fun i => X i ω) f - eval xh f) ^ 2 ∂μ ≤
      (∑ j ∈ range box.size, L j * u j) ^ 2 := by
  set N := box.size
  -- Bounds of the inputs: each deviation is at most the width of its range.
  have hbound : ∀ j < N, ∃ C, ∀ ω, |X j ω - xh j| ≤ C := by
    intro j hj
    refine ⟨((box[j].hi : ℚ) : ℝ) - box[j].lo, fun ω => ?_⟩
    have h1 := hX ω j hj
    have h2 := hxh j hj
    simp only [Interval.Mem, toR] at h1 h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  choose! C hC using hbound
  set d : ℕ → Ω → ℝ := fun j ω => X j ω - xh j
  have hdm : ∀ j, AEStronglyMeasurable (d j) μ := fun j =>
    ((hXm j).sub measurable_const).aestronglyMeasurable
  have hd2 : ∀ j < N, Integrable (fun ω => d j ω ^ 2) μ := fun j hj =>
    integrable_of_le ((hdm j).pow 2) (C := C j ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC j hj ω) 2
  have hdd : ∀ i < N, ∀ j < N, Integrable (fun ω => |d i ω| * |d j ω|) μ := fun i hi j hj =>
    integrable_of_le ((hdm i).norm.mul (hdm j).norm) (C := C i * C j) fun ω => by
      rw [abs_mul, abs_abs, abs_abs]
      exact mul_le_mul (hC i hi ω) (hC j hj ω) (abs_nonneg _)
        ((abs_nonneg _).trans (hC i hi ω))
  -- Pointwise: `(f(X) − f(x̂))² ≤ (Σ Lᵢ |dᵢ|)²`.
  set Z : Ω → ℝ := fun ω => ∑ j ∈ range N, L j * |d j ω|
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hL0 j) (abs_nonneg _)
  have hpt : ∀ ω, (eval (fun i => X i ω) f - eval xh f) ^ 2 ≤ Z ω ^ 2 := by
    intro ω
    have := abs_sub_le (hX ω) hxh (fun j hj => hout j hj ω) hs hL
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hZ2 : ∀ ω, Z ω ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N, L i * L j * (|d i ω| * |d j ω|) := by
    intro ω
    simp only [Z, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hZint : Integrable (fun ω => Z ω ^ 2) μ := by
    simp_rw [hZ2]
    exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      (hdd i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)).const_mul _
  have hYint : Integrable (fun ω => (eval (fun i => X i ω) f - eval xh f) ^ 2) μ :=
    hZint.mono' ((hY.sub aestronglyMeasurable_const).pow 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  calc ∫ ω, (eval (fun i => X i ω) f - eval xh f) ^ 2 ∂μ ≤ ∫ ω, Z ω ^ 2 ∂μ :=
        integral_mono hYint hZint hpt
    _ = ∑ i ∈ range N, ∑ j ∈ range N, L i * L j * ∫ ω, |d i ω| * |d j ω| ∂μ := by
        simp_rw [hZ2]
        rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
          (hdd i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)).const_mul _]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [integral_finsetSum _ fun j hj =>
          (hdd i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, L i * L j * (u i * u j) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have hi' := Finset.mem_range.1 hi
        have hj' := Finset.mem_range.1 hj
        exact mul_le_mul_of_nonneg_left (integral_abs_mul_le (hu i hi') (hu j hj') (hd2 i hi')
          (hd2 j hj') (hdd i hi' j hj') (hm i hi') (hm j hj')) (mul_nonneg (hL0 i) (hL0 j))
    _ = (∑ j ∈ range N, L j * u j) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Any correlation, as a variance**: under the hypotheses of `msq_le`, the variance of the
result is at most `(Σ Lᵢ uᵢ)²`. -/
theorem variance_le [IsProbabilityMeasure μ] {box : Array (Interval ℚ)} {f : Formula}
    {xh : ℕ → ℝ} (hxh : InBox box xh) {X : ℕ → Ω → ℝ} (hX : ∀ ω, InBox box (fun i => X i ω))
    (hout : ∀ j, box.size ≤ j → ∀ ω, X j ω = xh j) (hXm : ∀ i, Measurable (X i))
    (hY : AEStronglyMeasurable (fun ω => eval (fun i => X i ω) f) μ)
    (hs : ∀ j < box.size, (slope box j f).isSome) {L u : ℕ → ℝ} (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j < box.size, ∀ S, slope box j f = some S → (absMax S : ℝ) ≤ L j)
    (hu : ∀ j < box.size, 0 < u j) (hm : ∀ j < box.size, ∫ ω, (X j ω - xh j) ^ 2 ∂μ ≤ u j ^ 2) :
    variance (fun ω => eval (fun i => X i ω) f) μ ≤ (∑ j ∈ range box.size, L j * u j) ^ 2 := by
  have e : variance (fun ω => eval (fun i => X i ω) f) μ =
      variance (fun ω => eval (fun i => X i ω) f - eval xh f) μ := by
    have := variance_sub_const (μ := μ) hY (eval xh f)
    exact this.symm
  rw [e]
  exact (variance_le_expectation_sq (hY.sub aestronglyMeasurable_const)).trans
    (msq_le hxh hX hout hXm hY hs hL0 hL hu hm)

/-- **Independent inputs, linear model (the GUM formula, exact)**: if every slope range of
input `i` is the single number `cᵢ`, the inputs are pairwise independent, stay in the box, agree
with the estimates outside it, and have variance at most `uᵢ²`, then
`Var f(X) ≤ Σ cᵢ² uᵢ²`. -/
theorem variance_le_of_linear [IsProbabilityMeasure μ] {box : Array (Interval ℚ)} {f : Formula}
    {xh : ℕ → ℝ} (hxh : InBox box xh) {X : ℕ → Ω → ℝ} (hX : ∀ ω, InBox box (fun i => X i ω))
    (hout : ∀ j, box.size ≤ j → ∀ ω, X j ω = xh j) (hXm : ∀ i, Measurable (X i))
    {c : ℕ → ℚ} (hc : ∀ j < box.size, slope box j f = some (Interval.const (c j)))
    (hind : Set.Pairwise ↑(range box.size) fun i j => IndepFun (X i) (X j) μ)
    {u : ℕ → ℝ} (hv : ∀ j < box.size, variance (X j) μ ≤ u j ^ 2) :
    variance (fun ω => eval (fun i => X i ω) f) μ ≤
      ∑ j ∈ range box.size, ((c j : ℚ) : ℝ) ^ 2 * u j ^ 2 := by
  set N := box.size
  have hs : ∀ j < N, (slope box j f).isSome := fun j hj => by simp [hc j hj]
  -- Pointwise: `f(X) = f(x̂) + Σ cⱼ (Xⱼ − x̂ⱼ)`.
  have hpt : ∀ ω, eval (fun i => X i ω) f =
      (∑ j ∈ range N, ((c j : ℚ) : ℝ) * X j ω) +
        (eval xh f - ∑ j ∈ range N, ((c j : ℚ) : ℝ) * xh j) := by
    intro ω
    obtain ⟨σ, hσ, e⟩ := sub_eq_sum (hX ω) hxh (fun j hj => hout j hj ω) hs
    have hσc : ∀ j ∈ range N, σ j = ((c j : ℚ) : ℝ) := fun j hj => by
      have := hσ j (Finset.mem_range.1 hj) _ (hc j (Finset.mem_range.1 hj))
      simp only [Interval.Mem, toR, Interval.const] at this
      exact le_antisymm this.2 this.1
    rw [Finset.sum_congr rfl fun j hj => by rw [hσc j hj]] at e
    have : ∑ j ∈ range N, ((c j : ℚ) : ℝ) * (X j ω - xh j) =
        ∑ j ∈ range N, ((c j : ℚ) : ℝ) * X j ω - ∑ j ∈ range N, ((c j : ℚ) : ℝ) * xh j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hfun : (fun ω => eval (fun i => X i ω) f) = fun ω =>
      (∑ j ∈ range N, (fun ω => ((c j : ℚ) : ℝ) * X j ω)) ω +
        (eval xh f - ∑ j ∈ range N, ((c j : ℚ) : ℝ) * xh j) := by
    funext ω; rw [hpt ω, Finset.sum_apply]
  have hmeas : ∀ j, AEStronglyMeasurable (fun ω => ((c j : ℚ) : ℝ) * X j ω) μ := fun j =>
    ((hXm j).const_mul _).aestronglyMeasurable
  have hLp : ∀ j ∈ range N, MemLp (fun ω => ((c j : ℚ) : ℝ) * X j ω) 2 μ := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    refine MemLp.of_bound (hmeas j)
      (|((c j : ℚ) : ℝ)| * (|((box[j].lo : ℚ) : ℝ)| + |((box[j].hi : ℚ) : ℝ)|))
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := hX ω j hj'
    simp only [Interval.Mem, toR] at h1
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;>
      linarith [h1.1, h1.2, neg_abs_le ((box[j].lo : ℚ) : ℝ), le_abs_self ((box[j].hi : ℚ) : ℝ),
        abs_nonneg ((box[j].lo : ℚ) : ℝ), abs_nonneg ((box[j].hi : ℚ) : ℝ)]
  have hind' : Set.Pairwise ↑(range N) fun i j =>
      IndepFun (fun ω => ((c i : ℚ) : ℝ) * X i ω) (fun ω => ((c j : ℚ) : ℝ) * X j ω) μ :=
    fun i hi j hj hij => (hind hi hj hij).comp (measurable_const_mul _) (measurable_const_mul _)
  have hsm : AEStronglyMeasurable (∑ j ∈ range N, fun ω => ((c j : ℚ) : ℝ) * X j ω) μ := by
    have := Finset.aestronglyMeasurable_sum (range N) fun j _ => hmeas j
    exact this
  rw [hfun, variance_add_const hsm, IndepFun.variance_sum hLp hind']
  refine Finset.sum_le_sum fun j hj => ?_
  rw [variance_const_mul]
  exact mul_le_mul_of_nonneg_left (hv j (Finset.mem_range.1 hj)) (sq_nonneg _)

end Uncertainty

end Englib
