/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order

/-!
# The validation comparison: comparison error, validation uncertainty, model error

A validation exercise compares a simulation result `S` with an experimental value `D` of the
same quantity at the same conditions. The comparison error is `E = S − D`, and the model error
`δ_model` differs from `E` by the numerical, input and experimental errors (ASME V&V 20-2009,
Eq. (1-5-7), as quoted by Roache, "Interpretation of Validation Results Following ASME
V&V20-2009", *J. Verif. Valid. Uncert.* 2 (2017) 024501, Eqs. (1)–(2)). Those errors are
unknown; their uncertainties `U_num`, `U_input`, `U_D` combine into the validation uncertainty
`U_val`, and `δ_model` probably lies in `[E − U_val, E + U_val]` (Roache 2017, Eq. (5)).

Two aggregations of `U_val` (Roache 2017, independent errors):
* root-sum-square, `U_val = √(U_num² + U_input² + U_D²)` (Eq. (3));
* the more conservative `U_val = U_num + √(U_input² + U_D²)` (Eq. (4)), recommended by Roache
  because the distribution of the numerical error is "more like a shifted Gaussian".

Interpretation (Roache 2017): if `|E| ≥ 7 U_val` (case 1A, Eq. (8), a provisional factor
proposed by Roache), `E` estimates the model error; in every case, `|δ_model| ≤ U_val + |E|`
(case 2*, Eq. (9)).

## Main definitions

* `Comparison.Aggregation`, `Comparison.uVal`: the two aggregations.
* `Comparison.case1AFactor`: Roache's provisional factor `7`.

## Main statements

* `Comparison.uVal_le_iff`: **`U_val ≤ b` decided with fractions** (the square root squared
  out).
* `Comparison.abs_le_of_mem`: **in the interval `E ± U_val`, `|δ| ≤ U_val + |E|`** (Eq. (9)).

## Implementation notes

The uncertainties are those the user states (expanded, about 95 %, as in Roache 2017); nothing
here checks how they were estimated, nor that `S` and `D` describe the same quantity. "Probably"
in Eq. (5) is a statement of the uncertainty analysis, not a proof: the theorems are about the
interval. This transcription is from Roache 2017, not from the text of ASME V&V 20-2009 (not
reviewed against it).

## Tags

validation, model error, validation uncertainty, ASME V&V 20, comparison error

## Summary

- Contents: validation comparison error and validation uncertainty (ASME V&V 20-2009 as quoted
  by Roache 2017; Roache's conservative aggregation and cases 1A and 2*)
- Results: **exact decision of `U_val ≤ b`; the model error bound `|δ| ≤ U_val + |E|`**
-/

@[expose] public section

namespace Englib

namespace Comparison

/-- How the three uncertainties combine into `U_val` (Roache 2017). -/
inductive Aggregation where
  /-- Root-sum-square of the three, Eq. (3). -/
  | rss
  /-- `U_num` added to the root-sum-square of the other two, Eq. (4). -/
  | roache2017
  deriving DecidableEq, Repr

/-- The part of `U_val` outside the square root: `0` for `rss`, `U_num` for `roache2017`. -/
def offset : Aggregation → ℚ → ℚ
  | .rss, _ => 0
  | .roache2017, un => un

/-- The argument of the square root of `U_val`. -/
def radicand : Aggregation → ℚ → ℚ → ℚ → ℚ
  | .rss, un, ui, ud => un ^ 2 + ui ^ 2 + ud ^ 2
  | .roache2017, _, ui, ud => ui ^ 2 + ud ^ 2

/-- The validation uncertainty `U_val` (Roache 2017, Eq. (3) or (4)), in the units of the
quantity. -/
noncomputable def uVal (agg : Aggregation) (un ui ud : ℚ) : ℝ :=
  (offset agg un : ℝ) + Real.sqrt (radicand agg un ui ud)

/-- `uVal` is the formula of Eq. (3) for `rss`. -/
theorem uVal_rss (un ui ud : ℚ) :
    uVal .rss un ui ud = Real.sqrt ((un : ℝ) ^ 2 + (ui : ℝ) ^ 2 + (ud : ℝ) ^ 2) := by
  simp [uVal, offset, radicand]

/-- `uVal` is the formula of Eq. (4) for `roache2017`. -/
theorem uVal_roache (un ui ud : ℚ) :
    uVal .roache2017 un ui ud = un + Real.sqrt ((ui : ℝ) ^ 2 + (ud : ℝ) ^ 2) := by
  simp [uVal, offset, radicand]

/-- Roache's provisional factor of case 1A: `|E| ≥ 7 U_val` (Roache 2017, Eq. (8)); "a factor
of 10 would be unnecessarily conservative", 5 "possibly sufficient". -/
def case1AFactor : ℚ := 7

/-- The decidable form of `U_val ≤ b`. -/
def UValLe (agg : Aggregation) (un ui ud b : ℚ) : Prop :=
  0 ≤ b - offset agg un ∧ radicand agg un ui ud ≤ (b - offset agg un) ^ 2

instance (agg : Aggregation) (un ui ud b : ℚ) : Decidable (UValLe agg un ui ud b) := by
  unfold UValLe; infer_instance

/-- **`U_val ≤ b` decided with fractions**: the square root is squared out. -/
theorem uVal_le_iff (agg : Aggregation) (un ui ud b : ℚ) :
    uVal agg un ui ud ≤ b ↔ UValLe agg un ui ud b := by
  unfold uVal UValLe
  rw [← le_sub_iff_add_le', Real.sqrt_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Case 2\* of Roache 2017, Eq. (9)**: if the model error lies in `E ± U_val` (Eq. (5b)),
then `|δ| ≤ U_val + |E|`. -/
theorem abs_le_of_mem {E U δ : ℝ} (h₁ : E - U ≤ δ) (h₂ : δ ≤ E + U) : |δ| ≤ U + |E| := by
  rw [abs_le]
  constructor <;> cases abs_cases E <;> linarith

end Comparison

end Englib
