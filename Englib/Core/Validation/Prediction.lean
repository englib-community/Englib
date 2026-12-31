/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validation.Prediction.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# One prediction with its errors

The answer of a computer model differs from reality for three reasons, which the validation
standards keep apart: the *numerical* error (the program does not solve its equations exactly), the
*input* error (the loads and properties are known only within ranges) and the *model-form* error
(the equations are not reality). This module puts the three together for a linear model.

* The numerical part is a range `q` that holds the exact answer `Q` of the equations, for one set of
  reference inputs.
* The model is linear, so for other inputs the exact answer is `Q` times `load / reference` for each
  load and times `reference / coefficient` for each coefficient (`factor`).
* The model-form error is at most `e` over the ranges of the inputs.

## Main definitions

* `Prediction.Input.factor`, `Prediction.factor`: how the answer changes with the inputs.
* `Prediction.modelIn`: the range of the exact model over a box of inputs.
* `Prediction.meets`: that range, widened by the model-form error, is within the limits.

## Main statements

* `Prediction.modelIn_mem`: **the exact model is in the range computed**, at every point of the box.
* `Prediction.within`: **reality is within the limits** if it is within `e` of the model.

## Implementation notes

The three errors are added, not combined as a root of squares: nothing is assumed about their
distributions or independence.

## Tags

validation, verification, uncertainty, prediction, model form, numerical error

## Summary

- Contents: numerical, input and model-form errors of one prediction
- Results: **reality is within the limits when the exact model's range over the inputs, widened by
  the model-form error, is**
-/

@[expose] public section

namespace Englib.Prediction

variable {n : ℕ}

/-- The factor of one input at the value `x`. -/
noncomputable def Input.factor (i : Input) (x : ℝ) : ℝ :=
  match i.role with
  | .load => x / i.ref
  | .coefficient => i.ref / x

/-- The product of the factors of all inputs. -/
noncomputable def factor (I : Fin n → Input) (x : Fin n → ℝ) : ℝ :=
  ((List.finRange n).map fun j => (I j).factor (x j)).prod

/-- The point `x` is in the box `B`. -/
def InBox (B : Fin n → ℚ × ℚ) (x : Fin n → ℝ) : Prop :=
  ∀ j, ((B j).1 : ℝ) ≤ x j ∧ x j ≤ (B j).2

lemma Input.factor_mem {i : Input} {b : ℚ × ℚ} {x : ℝ} (hr : 0 < i.ref) (hb : 0 < b.1)
    (h1 : (b.1 : ℝ) ≤ x) (h2 : x ≤ b.2) :
    (0 : ℝ) < (i.factorIn b).1 ∧ ((i.factorIn b).1 : ℝ) ≤ i.factor x ∧
      i.factor x ≤ (i.factorIn b).2 := by
  have hr' : (0 : ℝ) < i.ref := by exact_mod_cast hr
  have hb' : (0 : ℝ) < b.1 := by exact_mod_cast hb
  have hx : 0 < x := hb'.trans_le h1
  have hb2 : (0 : ℝ) < b.2 := hx.trans_le h2
  unfold Input.factorIn Input.factor
  cases i.role
  · refine ⟨?_, ?_, ?_⟩ <;> push_cast
    · positivity
    · gcongr
    · gcongr
  · refine ⟨?_, ?_, ?_⟩ <;> push_cast
    · positivity
    · gcongr
    · gcongr

/-- **The product of the factors is in the range computed**, which is above 0. -/
theorem factor_mem {I : Fin n → Input} {B : Fin n → ℚ × ℚ} (h : boxOk I B = true)
    {x : Fin n → ℝ} (hx : InBox B x) :
    (0 : ℝ) < (factors I B).1 ∧ ((factors I B).1 : ℝ) ≤ factor I x ∧
      factor I x ≤ (factors I B).2 := by
  simp only [boxOk, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq] at h
  unfold factors factor
  induction List.finRange n with
  | nil => simp
  | cons j l ih =>
    obtain ⟨a0, a1, a2⟩ := Input.factor_mem (h j).1.1 (h j).1.2 (hx j).1 (hx j).2
    obtain ⟨b0, b1, b2⟩ := ih
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, mulPos, Rat.cast_mul]
    exact ⟨mul_pos a0 b0, mul_le_mul a1 b1 b0.le (a0.le.trans a1),
      mul_le_mul a2 b2 (b0.le.trans b1) (a0.le.trans (a1.trans a2))⟩

lemma scaled_mem (s : ℚ) {q : ℚ × ℚ} {Q : ℝ} (h1 : (q.1 : ℝ) ≤ Q) (h2 : Q ≤ q.2) :
    ((scaled s q).1 : ℝ) ≤ s * Q ∧ s * Q ≤ (scaled s q).2 := by
  unfold scaled
  split_ifs with hs
  · have : (0 : ℝ) ≤ s := by exact_mod_cast hs
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h1 this, mul_le_mul_of_nonneg_left h2 this⟩
  · have : (s : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hs).le
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left h2 this, mul_le_mul_of_nonpos_left h1 this⟩

lemma times_mem {q f : ℚ × ℚ} {Q F : ℝ} (h1 : (q.1 : ℝ) ≤ Q) (h2 : Q ≤ q.2)
    (h0 : (0 : ℝ) < f.1) (h3 : (f.1 : ℝ) ≤ F) (h4 : F ≤ f.2) :
    ((times q f).1 : ℝ) ≤ Q * F ∧ Q * F ≤ (times q f).2 := by
  have hF : 0 ≤ F := h0.le.trans h3
  unfold times
  push_cast
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hF)
    rcases le_total 0 (q.1 : ℝ) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 h)
  · refine le_trans (mul_le_mul_of_nonneg_right h2 hF) ?_
    rcases le_total 0 (q.2 : ℝ) with h | h
    · exact (mul_le_mul_of_nonneg_left h4 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h3 h).trans (le_max_left _ _)

/-- **The exact model is in the range computed**, at every point of the box. -/
theorem modelIn_mem {I : Fin n → Input} {B : Fin n → ℚ × ℚ} (h : boxOk I B = true)
    {x : Fin n → ℝ} (hx : InBox B x) (s : ℚ) {q : ℚ × ℚ} {Q : ℝ} (h1 : (q.1 : ℝ) ≤ Q)
    (h2 : Q ≤ q.2) :
    ((modelIn I s q B).1 : ℝ) ≤ s * Q * factor I x ∧
      s * Q * factor I x ≤ (modelIn I s q B).2 := by
  obtain ⟨a, b⟩ := scaled_mem s h1 h2
  obtain ⟨c0, c1, c2⟩ := factor_mem h hx
  exact times_mem a b c0 c1 c2

/-- **Reality is within the limits**: `g` is within `e` of the model `m`, the model is in the range
`r`, and the range widened by `e` meets the limits. -/
theorem within {r : ℚ × ℚ} {e : ℚ} {low high : Option ℚ} (h : meets r e low high = true)
    {m g : ℝ} (h1 : (r.1 : ℝ) ≤ m) (h2 : m ≤ r.2) (he : |m - g| ≤ e) :
    (∀ l ∈ low, (l : ℝ) ≤ g) ∧ ∀ u ∈ high, g ≤ (u : ℝ) := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  simp only [meets, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at h
  constructor
  · intro l hl
    have : (l : ℝ) ≤ r.1 - e := by exact_mod_cast h.1 l hl
    linarith
  · intro u hu
    have : (r.2 : ℝ) + e ≤ u := by exact_mod_cast h.2 u hu
    linarith

end Englib.Prediction
