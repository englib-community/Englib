/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Validation metric: the area between distributions

Model validation compares what a model predicts with what experiments measure. When both are
samples of a quantity (several simulations with uncertain inputs, several measurements), the
*area metric* of Oberkampf and Roy (*Verification and Validation in Scientific Computing*,
Cambridge University Press, 2010, Section 12.8.2.2, Eq. (12.52)) is the area between the
cumulative distribution `F` of the model and the empirical one `Sₙ` of the data:

  `d(F, Sₙ) = ∫ |F(x) − Sₙ(x)| dx`.

It has the units of the quantity, measures the mismatch of the whole distributions, and has no
sign. When the model gives an interval for each sample (epistemic uncertainty), its prediction
is a probability box, between the distribution of the lower ends (above) and that of the upper
ends (below); the metric is then the area outside the box (Section 12.8.5), zero when the data
lie inside it.

Here the model and the data are lists of fractions, and their distributions are empirical step
functions (Eqs. (12.50)–(12.51)). The area is then a finite sum, computed exactly, and is
**proved equal to the integral** over the real line.

## Main definitions

* `AreaMetric.ecdf`, `AreaMetric.ecdfR`: the empirical distribution of a list, over `ℚ` and `ℝ`.
* `AreaMetric.gap`: the distance from `s` to the band `[fl, fu]`.
* `AreaMetric.integrand`, `AreaMetric.areaMetric`: Eq. (12.52), with a probability box.
* `AreaMetric.areaSum`: the area as a sum over the pieces between consecutive sample values.
* `AreaMetric.Breaks`: a decidable check that the pieces cover all sample values.

## Main statements

* `AreaMetric.areaMetric_eq`: **the integral of Eq. (12.52) equals the exact sum**.
* `AreaMetric.gap_self`: with point samples (no box), the integrand is `|Sₙ(x) − F(x)|`.

## Implementation notes

The sum is over the pieces `[b, c)` between consecutive breakpoints; the checker computes the
breakpoints and checks (`Breaks`) that no sample lies strictly inside a piece, so the step
functions are constant there. Which samples to compare, and whether a given area is small
enough for an intended use, are not mathematical questions: the requirement is the user's
(Oberkampf and Roy 2010, Chapter 13).

## Tags

validation metric, area metric, empirical distribution, probability box, Wasserstein distance

## Summary

- Contents: area validation metric of Oberkampf and Roy (2010), Eq. (12.52), with p-boxes
- Results: **the exact sum is the integral of the area between the distributions**
-/

@[expose] public section

open MeasureTheory

namespace Englib

namespace AreaMetric

/-- The empirical distribution of the samples `xs` at `x`: the fraction of samples at most `x`
(right-continuous; Oberkampf and Roy 2010, Eqs. (12.50)–(12.51)). `0` for an empty list. -/
def ecdf (xs : List ℚ) (x : ℚ) : ℚ := (xs.countP (fun a => decide (a ≤ x)) : ℚ) / xs.length

/-- `ecdf` at a real point. -/
noncomputable def ecdfR (xs : List ℚ) (x : ℝ) : ℝ :=
  (xs.countP (fun a : ℚ => decide ((a : ℝ) ≤ x)) : ℝ) / xs.length

/-- The left-continuous version (fraction of samples below `x`), used in the proofs. -/
noncomputable def ecdfLt (xs : List ℚ) (x : ℝ) : ℝ :=
  (xs.countP (fun a : ℚ => decide ((a : ℝ) < x)) : ℝ) / xs.length

/-- The distance from `s` to the band `[fl, fu]`: `max 0 (max (s − fu) (fl − s))`. -/
def gap {K : Type*} [LinearOrder K] [Zero K] [Sub K] (fl fu s : K) : K :=
  max 0 (max (s - fu) (fl - s))

/-- **With no band, the gap is the absolute difference**: `gap f f s = |s − f|`. -/
theorem gap_self {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (f s : K) : gap f f s = |s - f| := by
  unfold gap
  rw [abs_eq_max_neg, neg_sub, max_eq_right (le_max_iff.2 ?_)]
  rcases le_total f s with h | h
  · exact Or.inl (sub_nonneg.2 h)
  · exact Or.inr (sub_nonneg.2 h)

/-- The integrand of Eq. (12.52) with a probability box: the distance from the distribution of
the data `ys` to the band between the distributions of the upper ends `hi` (below) and of the
lower ends `lo` (above) of the model's samples. -/
noncomputable def integrand (lo hi ys : List ℚ) (x : ℝ) : ℝ :=
  gap (ecdfR hi x) (ecdfR lo x) (ecdfR ys x)

/-- **The area metric** `∫ gap dx` over the real line (Oberkampf and Roy 2010, Eq. (12.52); with
point samples, `lo = hi` and the integrand is `|Sₙ − F|`). In the units of the quantity. -/
noncomputable def areaMetric (lo hi ys : List ℚ) : ℝ := ∫ x, integrand lo hi ys x

/-- The pieces `(b, c)` between consecutive breakpoints of `b :: rest`. -/
def pieces : ℚ → List ℚ → List (ℚ × ℚ)
  | _, [] => []
  | b, c :: rest => (b, c) :: pieces c rest

/-- The last breakpoint of `b :: rest`. -/
def lastOf : ℚ → List ℚ → ℚ
  | b, [] => b
  | _, c :: rest => lastOf c rest

/-- The area as a sum over the pieces: `Σ (c − b) · gap` at `b`, exact. -/
def areaSum (lo hi ys : List ℚ) (b : ℚ) (rest : List ℚ) : ℚ :=
  ((pieces b rest).map fun p => (p.2 - p.1) * gap (ecdf hi p.1) (ecdf lo p.1) (ecdf ys p.1)).sum

/-- The breakpoints `b :: rest` fit the samples `all`: the pieces are nonempty, no sample lies
strictly inside one, and the samples lie between the first and the last breakpoint. -/
def Breaks (all : List ℚ) (b : ℚ) (rest : List ℚ) : Prop :=
  (∀ p ∈ pieces b rest, p.1 < p.2) ∧ (∀ p ∈ pieces b rest, ∀ a ∈ all, a ≤ p.1 ∨ p.2 ≤ a) ∧
    ∀ a ∈ all, b ≤ a ∧ a ≤ lastOf b rest

instance (all : List ℚ) (b : ℚ) (rest : List ℚ) : Decidable (Breaks all b rest) := by
  unfold Breaks; infer_instance

/-- A function constant on each piece `(b, c]` is integrable, and its integral is the sum. -/
theorem integral_pieces (f : ℝ → ℝ) (v : ℚ → ℝ) : ∀ (b : ℚ) (rest : List ℚ),
    (∀ p ∈ pieces b rest, p.1 < p.2) →
    (∀ p ∈ pieces b rest, ∀ x ∈ Set.Ioc (p.1 : ℝ) p.2, f x = v p.1) →
    IntervalIntegrable f volume b (lastOf b rest) ∧
      ∫ x in (b : ℝ)..(lastOf b rest), f x =
        ((pieces b rest).map fun p => ((p.2 - p.1 : ℚ) : ℝ) * v p.1).sum
  | b, [] => by
    intro _ _
    simp [pieces, lastOf]
  | b, c :: rest => by
    intro hlt hf
    obtain ⟨ih1, ih2⟩ := integral_pieces f v c rest
      (fun p hp => hlt p (by simp [pieces, hp])) (fun p hp => hf p (by simp [pieces, hp]))
    have hbc : (b : ℝ) < c := by exact_mod_cast hlt (b, c) (by simp [pieces])
    have hconst : Set.EqOn (fun _ => v b) f (Set.uIoc (b : ℝ) c) := by
      intro x hx
      rw [Set.uIoc_of_le hbc.le] at hx
      exact (hf (b, c) (by simp [pieces]) x hx).symm
    have hi1 : IntervalIntegrable f volume b c := intervalIntegrable_const.congr hconst
    refine ⟨hi1.trans ih1, ?_⟩
    change ∫ x in (b : ℝ)..(lastOf c rest), f x = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 ih1, ih2]
    have : ∫ x in (b : ℝ)..c, f x = ∫ _ in (b : ℝ)..c, v b :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => (hconst hx).symm)
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
    simp [pieces]

/-- On a piece `(b, c]` with no sample strictly inside, the left-continuous distribution is the
value of `ecdf` at `b`. -/
lemma ecdfLt_eq {xs : List ℚ} {b c : ℚ} (hsep : ∀ a ∈ xs, a ≤ b ∨ c ≤ a) {x : ℝ}
    (hx : x ∈ Set.Ioc (b : ℝ) c) : ecdfLt xs x = (ecdf xs b : ℝ) := by
  unfold ecdfLt ecdf
  have : xs.countP (fun a : ℚ => decide ((a : ℝ) < x)) = xs.countP (fun a => decide (a ≤ b)) := by
    refine List.countP_congr fun a ha => ?_
    simp only [decide_eq_true_eq]
    rcases hsep a ha with h | h
    · have : (a : ℝ) ≤ b := by exact_mod_cast h
      exact ⟨fun _ => h, fun _ => lt_of_le_of_lt this hx.1⟩
    · have : (c : ℝ) ≤ a := by exact_mod_cast h
      have hbc : b < c := by exact_mod_cast hx.1.trans_le hx.2
      exact ⟨fun h' => absurd (hx.2.trans this) (not_le.2 h'),
        fun h' => absurd (h'.trans_lt (hbc.trans_le h)) (lt_irrefl a)⟩
  rw [this]
  push_cast
  rfl

/-- Left of every sample, the left-continuous distribution is `0`. -/
lemma ecdfLt_left {xs : List ℚ} {b : ℚ} (h : ∀ a ∈ xs, b ≤ a) {x : ℝ} (hx : x ≤ b) :
    ecdfLt xs x = 0 := by
  unfold ecdfLt
  rw [List.countP_eq_zero.2 fun a ha => ?_]
  · simp
  · have : (b : ℝ) ≤ a := by exact_mod_cast h a ha
    simp only [decide_eq_true_eq, not_lt]
    linarith

/-- Right of every sample, the left-continuous distribution of a nonempty list is `1`. -/
lemma ecdfLt_right {xs : List ℚ} (hne : xs ≠ []) {e : ℚ} (h : ∀ a ∈ xs, a ≤ e) {x : ℝ}
    (hx : (e : ℝ) < x) : ecdfLt xs x = 1 := by
  unfold ecdfLt
  rw [List.countP_eq_length.2 fun a ha => ?_]
  · have : (xs.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hne).ne'
    exact div_self this
  · have : (a : ℝ) ≤ e := by exact_mod_cast h a ha
    simp only [decide_eq_true_eq]
    linarith

/-- Away from the sample values, `≤` and `<` give the same distribution. -/
lemma ecdfR_eq_ecdfLt {xs : List ℚ} {x : ℝ} (hx : ∀ a ∈ xs, (a : ℝ) ≠ x) :
    ecdfR xs x = ecdfLt xs x := by
  unfold ecdfR ecdfLt
  congr 2
  refine List.countP_congr fun a ha => ?_
  simp only [decide_eq_true_eq]
  exact ⟨fun h => lt_of_le_of_ne h (hx a ha), le_of_lt⟩

/-- The integrand with left-continuous distributions. -/
noncomputable def integrandLt (lo hi ys : List ℚ) (x : ℝ) : ℝ :=
  gap (ecdfLt hi x) (ecdfLt lo x) (ecdfLt ys x)

lemma gap_zero : gap (0 : ℝ) 0 0 = 0 := by simp [gap]

lemma gap_one : gap (1 : ℝ) 1 1 = 0 := by simp [gap]

/-- **The area metric is the exact sum**: when the breakpoints fit all samples and every list is
nonempty, `∫ gap dx` of Eq. (12.52) equals `areaSum`. -/
theorem areaMetric_eq {lo hi ys : List ℚ} {b : ℚ} {rest : List ℚ}
    (hlo : lo ≠ []) (hhi : hi ≠ []) (hys : ys ≠ []) (h : Breaks (lo ++ hi ++ ys) b rest) :
    areaMetric lo hi ys = areaSum lo hi ys b rest := by
  obtain ⟨hlt, hsep, hrange⟩ := h
  set e := lastOf b rest
  have hsub : ∀ {xs : List ℚ}, (∀ a ∈ xs, a ∈ lo ++ hi ++ ys) →
      (∀ p ∈ pieces b rest, ∀ a ∈ xs, a ≤ p.1 ∨ p.2 ≤ a) ∧ ∀ a ∈ xs, b ≤ a ∧ a ≤ e :=
    fun hm => ⟨fun p hp a ha => hsep p hp a (hm a ha), fun a ha => hrange a (hm a ha)⟩
  have Hlo := hsub (xs := lo) (fun a ha => by simp [ha])
  have Hhi := hsub (xs := hi) (fun a ha => by simp [ha])
  have Hys := hsub (xs := ys) (fun a ha => by simp [ha])
  -- 1. `≤` and `<` agree away from the finitely many sample values
  have hae : integrand lo hi ys =ᵐ[volume] integrandLt lo hi ys := by
    have hfin : ((fun a : ℚ => (a : ℝ)) '' {a | a ∈ lo ++ hi ++ ys}).Finite :=
      (List.finite_toSet _).image _
    filter_upwards [(measure_eq_zero_iff_ae_notMem).1 (hfin.measure_zero volume)] with x hx
    have hne : ∀ a ∈ lo ++ hi ++ ys, (a : ℝ) ≠ x := fun a ha h' => hx ⟨a, ha, h'⟩
    unfold integrand integrandLt
    rw [ecdfR_eq_ecdfLt (fun a ha => hne a (by simp [ha])),
      ecdfR_eq_ecdfLt (fun a ha => hne a (by simp [ha])),
      ecdfR_eq_ecdfLt (fun a ha => hne a (by simp [ha]))]
  -- 2. outside `(b, e]` the integrand is `0`
  have hout : ∀ x ∉ Set.Ioc (b : ℝ) e, integrandLt lo hi ys x = 0 := by
    intro x hx
    rcases not_and_or.1 hx with h | h
    · have hx' : x ≤ b := le_of_not_gt h
      unfold integrandLt
      rw [ecdfLt_left (fun a ha => (Hhi.2 a ha).1) hx',
        ecdfLt_left (fun a ha => (Hlo.2 a ha).1) hx',
        ecdfLt_left (fun a ha => (Hys.2 a ha).1) hx', gap_zero]
    · have hx' : (e : ℝ) < x := lt_of_not_ge h
      unfold integrandLt
      rw [ecdfLt_right hhi (fun a ha => (Hhi.2 a ha).2) hx',
        ecdfLt_right hlo (fun a ha => (Hlo.2 a ha).2) hx',
        ecdfLt_right hys (fun a ha => (Hys.2 a ha).2) hx', gap_one]
  -- 3. on each piece it is constant
  have hpiece : ∀ p ∈ pieces b rest, ∀ x ∈ Set.Ioc (p.1 : ℝ) p.2, integrandLt lo hi ys x =
      ((gap (ecdf hi p.1) (ecdf lo p.1) (ecdf ys p.1) : ℚ) : ℝ) := by
    intro p hp x hx
    unfold integrandLt
    rw [ecdfLt_eq (Hhi.1 p hp) hx, ecdfLt_eq (Hlo.1 p hp) hx, ecdfLt_eq (Hys.1 p hp) hx]
    simp [gap]
  have hbe : (b : ℝ) ≤ e := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ys hys
    exact_mod_cast (Hys.2 a ha).1.trans (Hys.2 a ha).2
  obtain ⟨-, hint⟩ := integral_pieces (integrandLt lo hi ys)
    (fun q => ((gap (ecdf hi q) (ecdf lo q) (ecdf ys q) : ℚ) : ℝ)) b rest hlt hpiece
  unfold areaMetric
  rw [integral_congr_ae hae, ← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← intervalIntegral.integral_of_le hbe, hint, areaSum, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp

end AreaMetric

end Englib
