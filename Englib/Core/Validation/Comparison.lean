/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validation.Comparison.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order

/-!
# The validation comparison: comparison error, validation uncertainty, model error

A validation exercise compares a simulation result `S` with an experimental value `D` of the
same quantity at the same conditions. The comparison error is `E = S − D`, and the model error
`δ_model` differs from `E` by the numerical, input and experimental errors (the framework of
ASME V&V 20-2009). Those errors are unknown; their uncertainties `U_num`, `U_input`, `U_D`
combine into the validation uncertainty `U_val`, and `δ_model` probably lies in
`[E − U_val, E + U_val]`.

Two aggregations of `U_val` (independent errors):
* root-sum-square, `U_val = √(U_num² + U_input² + U_D²)`;
* the more conservative `U_val = U_num + √(U_input² + U_D²)`, for when the distribution of the
  numerical error is more like a shifted Gaussian.

Interpretation: if `|E| ≥ 7 U_val` (case 1A, with a provisional factor `7`), `E` estimates the
model error; in every case, `|δ_model| ≤ U_val + |E|` (case 2*).

Sources: the conservative aggregation, recommended for high-consequence applications, is in
P. J. Roache's public workshop slides (University of Notre Dame, 2011, slides 5–6); the factor
`7` and the cases 1A and 2* are from P. J. Roache, "Interpretation of validation results
following ASME V&V20-2009", J. Verif. Valid. Uncert. Quantif. 2 (2017) 024501, Eqs. (3)–(9).
The public conference paper of L. Eça, K. Dowding and P. J. Roache, "On the interpretation and
scope of the V&V 20 standard for verification and validation in computational fluid dynamics
and heat transfer", VVS2020-13077 (Sandia report SAND2020-3788C, OSTI), page 5,
restates that a factor `10` is unnecessarily conservative and that `7` is proposed.

## Main definitions

* `Comparison.Aggregation`, `Comparison.uVal`: the two aggregations.
* `Comparison.case1AFactor`: the provisional factor `7` of case 1A.

## Main statements

* `Comparison.uVal_le_iff`: **`U_val ≤ b` decided with fractions** (the square root squared
  out).
* `Comparison.abs_le_of_mem`: **in the interval `E ± U_val`, `|δ| ≤ U_val + |E|`** (case 2*).

## Implementation notes

The uncertainties are those the user states (expanded, about 95 %); nothing here checks how
they were estimated, nor that `S` and `D` describe the same quantity. "Probably" is a statement
of the uncertainty analysis, not a proof: the theorems are about the interval. The formulas are
stated as Englib uses them; they were not transcribed from the text of ASME V&V 20-2009 (not
reviewed against it).

## Tags

validation, model error, validation uncertainty, ASME V&V 20, comparison error

## Summary

- Contents: validation comparison error and validation uncertainty (after ASME V&V 20-2009;
  root-sum-square and conservative aggregations, cases 1A and 2*)
- Results: **exact decision of `U_val ≤ b`; the model error bound `|δ| ≤ U_val + |E|`**
-/

@[expose] public section

namespace Englib

namespace Comparison

/-- The validation uncertainty `U_val` (root-sum-square or conservative), in the units of the
quantity. -/
noncomputable def uVal (agg : Aggregation) (un ui ud : ℚ) : ℝ :=
  (offset agg un : ℝ) + Real.sqrt (radicand agg un ui ud)

/-- `uVal` is the root-sum-square formula for `rss`. -/
theorem uVal_rss (un ui ud : ℚ) :
    uVal .rss un ui ud = Real.sqrt ((un : ℝ) ^ 2 + (ui : ℝ) ^ 2 + (ud : ℝ) ^ 2) := by
  simp [uVal, offset, radicand]

/-- `uVal` is the conservative formula for `conservative`. -/
theorem uVal_conservative (un ui ud : ℚ) :
    uVal .conservative un ui ud = un + Real.sqrt ((ui : ℝ) ^ 2 + (ud : ℝ) ^ 2) := by
  simp [uVal, offset, radicand]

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

/-- **Case 2\***: if the model error lies in `E ± U_val`,
then `|δ| ≤ U_val + |E|`. -/
theorem abs_le_of_mem {E U δ : ℝ} (h₁ : E - U ≤ δ) (h₂ : δ ≤ E + U) : |δ| ≤ U + |E| := by
  rw [abs_le]
  constructor <;> cases abs_cases E <;> linarith

end Comparison

end Englib
