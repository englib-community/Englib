/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Credibility.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith

/-!
# Maturity of a simulation effort: PCMM and the NASA-STD-7009B assessment levels

The predictive capability maturity model (PCMM) of Oberkampf, Trucano and Pilch (Sandia report
SAND2007-5948, 2007), as presented by Oberkampf and Roy (*Verification and Validation in
Scientific Computing*, Cambridge University Press, 2010, Section 15.2), scores six elements of a
simulation effort for an application, from maturity level 0 to 3, in tenths (Section 15.2.2):

1. representation and geometric fidelity;
2. physics and material model fidelity;
3. code verification;
4. solution verification;
5. model validation;
6. uncertainty quantification and sensitivity analysis.

Project requirements use the same scale (Section 15.3.1). Each element is then coloured by how
far the assessment falls short of the requirement: green when it meets it, yellow when it falls
short by one level or less, pink by two or less, red by three or less (Table 15.4). The elements
must not be averaged into one number; when scores must be aggregated, the triple
`[min, mean, max]` keeps the worst one in sight (Eq. (15.1)).

A second scale is that of NASA-STD-7009B (*Standard for Models and Simulations*, NASA Office of
the Chief Engineer, approved 2024-03-05): five factors of the M&S capability (4.2.1.8,
requirement [M&S 48]) and six factors of the M&S results (4.3.6.1, [M&S 31]) are each assessed
at a level, a discrete step with no partial credit; the levels shown 0 to 4 in Appendix E are an
illustrative labelling that a project may change. The project records thresholds ([M&S 43e]); the
outcome is the assessed level and the gap to the threshold of each factor (4.3.8); factors are
not to be compared or combined (Appendix E.2).

A third is the risk-informed framework of the FDA guidance *Assessing the Credibility of
Computational Modeling and Simulation in Medical Device Submissions* (Food and Drug
Administration, United States, 17 November 2023; nonbinding recommendations), after ASME V&V 40:
the model risk combines model influence and decision consequence (Section VI.A.(3), Figure 2, a
3 × 3 grid read here as the sum of the two grades, five levels from low to high; transcribed from
the figure, not reviewed); for each credibility factor a gradation of levels is defined, and a
goal or an assessed level below the level commensurate with model risk needs a rationale
(Step 5.3).

## Main definitions

* `Credibility.InScale s`: `0 ≤ s ≤ 3` in tenths.
* `Credibility.Colour`, `Credibility.colour assessed required`: the colours of Table 15.4.
* `Credibility.triple`: the aggregation triple of Eq. (15.1).
* `Credibility.nasaMaxLevel`, `Credibility.nasaGap`: the NASA-STD-7009B labels and the gap of a
  factor to its threshold.
* `Credibility.fda2023Risk`, `Credibility.GridMonotone`, `Credibility.FactorOk`: the model risk
  of the FDA 2023 guidance and the check of a credibility factor.

## Main statements

* `Credibility.colour_green_iff`: **green exactly when the assessment meets the requirement**.
* `Credibility.shortfall_le_three`: on the scale, the shortfall is at most 3, so a colour always
  applies.
* `Credibility.triple_ordered`: **`min ≤ mean ≤ max`**.
* `Credibility.nasaGap_eq_zero_iff`: **no gap exactly when the level reaches the threshold**.
* `Credibility.fda2023_monotone`: the grid of Figure 2 is monotone.
* `Credibility.FactorOk.rationale_of_goal_lt`, `rationale_of_assessed_lt`,
  `FactorOk.goal_le_assessed`: **a factor that passes has a rationale for every level below the
  commensurate one, and reaches its goal**.

## Implementation notes

A score is an assessor's judgement against the descriptors of Table 15.3; nothing here checks
the judgement. The maturity of the process is not the accuracy of the predictions
(Section 15.2.2).

## Tags

credibility, maturity model, PCMM, verification and validation, requirements

## Summary

- Contents: PCMM scores, requirements and colours (Oberkampf and Roy 2010, Section 15.2–15.3);
  NASA-STD-7009B factor levels and thresholds; FDA 2023 risk-informed credibility
- Results: **green exactly when every assessment meets its requirement; the aggregation triple
  is ordered; no NASA gap exactly when the level reaches its threshold**
-/

@[expose] public section

namespace Englib

namespace Credibility

/-- **Green exactly when the assessment meets the requirement.** -/
theorem colour_green_iff (a r : ℚ) : colour a r = .green ↔ r ≤ a := by
  unfold colour
  split_ifs with h1 h2 h3 <;> simp [h1]

/-- On the scale, the shortfall is at most `3`: red is the worst case. -/
theorem shortfall_le_three {a r : ℚ} (ha : InScale a) (hr : InScale r) : r - a ≤ 3 := by
  have := ha.1
  have := hr.2.1
  simp only [maxLevel] at *
  linarith

lemma foldr_min_le : ∀ (s : List ℚ) (b : ℚ), ∀ x ∈ s, s.foldr min b ≤ x
  | [], _, _, h => by simp at h
  | y :: s, b, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (foldr_min_le s b x h)

lemma le_foldr_max : ∀ (s : List ℚ) (b : ℚ), ∀ x ∈ s, x ≤ s.foldr max b
  | [], _, _, h => by simp at h
  | y :: s, b, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max s b x h).trans (le_max_right _ _)

lemma sum_ge (s : List ℚ) (m : ℚ) (h : ∀ x ∈ s, m ≤ x) : s.length * m ≤ s.sum := by
  induction s with
  | nil => simp
  | cons y s ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have := ih fun x hx => h x (by simp [hx])
    have := h y (by simp)
    linarith

lemma sum_le (s : List ℚ) (M : ℚ) (h : ∀ x ∈ s, x ≤ M) : s.sum ≤ s.length * M := by
  induction s with
  | nil => simp
  | cons y s ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have := ih fun x hx => h x (by simp [hx])
    have := h y (by simp)
    linarith

/-- **The aggregation triple is ordered**: `min ≤ mean ≤ max` for nonempty scores. -/
theorem triple_ordered {s : List ℚ} (hs : s ≠ []) :
    (triple s).1 ≤ (triple s).2.1 ∧ (triple s).2.1 ≤ (triple s).2.2 := by
  have hn : (0 : ℚ) < s.length := by exact_mod_cast List.length_pos_iff.2 hs
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil s hs
  unfold triple
  refine ⟨(le_div_iff₀ hn).2 ?_, (div_le_iff₀ hn).2 ?_⟩
  · rw [mul_comm]; exact sum_ge s _ (foldr_min_le s _)
  · rw [mul_comm]; exact sum_le s _ (le_foldr_max s _)

/-! ### NASA-STD-7009B factor levels -/

/-- **No gap exactly when the assessed level reaches the threshold.** -/
theorem nasaGap_eq_zero_iff (a t : ℕ) : nasaGap a t = 0 ↔ t ≤ a := by
  unfold nasaGap; omega

/-- On the labels `0` to `4`, a gap is at most `4`. -/
theorem nasaGap_le {a t : ℕ} (ht : t ≤ nasaMaxLevel) : nasaGap a t ≤ nasaMaxLevel := by
  unfold nasaGap; omega

/-! ### Risk-informed credibility (FDA 2023 guidance) -/

/-- The grid of Figure 2 is monotone. -/
theorem fda2023_monotone : GridMonotone fda2023Grid := by decide

/-- More influence or a worse consequence never lowers the risk of Figure 2. -/
theorem fda2023Risk_mono {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    fda2023Risk i j ≤ fda2023Risk i' j' := by
  unfold fda2023Risk; omega

/-- **A goal below the commensurate level comes with a rationale.** -/
theorem FactorOk.rationale_of_goal_lt {f : Factor} (h : FactorOk f) {g : ℕ}
    (hg : f.goal = some g) (hlt : g < f.commensurate) : f.rationale = true :=
  (h.2.2.2.1 g (by simp [hg])).2.2 hlt

/-- **An assessed level below the commensurate level comes with a justification.** -/
theorem FactorOk.rationale_of_assessed_lt {f : Factor} (h : FactorOk f) {a : ℕ}
    (ha : f.assessed = some a) (hlt : a < f.commensurate) : f.rationale = true :=
  (h.2.2.2.2 a (by simp [ha])).2.2.1 hlt

/-- **An assessed level reaches the goal.** -/
theorem FactorOk.goal_le_assessed {f : Factor} (h : FactorOk f) {g a : ℕ}
    (hg : f.goal = some g) (ha : f.assessed = some a) : g ≤ a :=
  (h.2.2.2.2 a (by simp [ha])).2.2.2 g (by simp [hg])

end Credibility

end Englib
