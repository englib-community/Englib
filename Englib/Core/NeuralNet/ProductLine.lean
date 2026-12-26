/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.ProductLine.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Planes below a product of two variables

A product `x y` of two variables of a box is neither convex nor concave, but it is linear in each of
them. So `A x y − d x − e y` is least at a corner of the box, for **any** slopes `d` and `e`: the
constant of a plane below `A x y` is the least of four numbers (`mulConst`), and the choice of the
slopes needs no proof. The planes of McCormick are two such choices. For a square the two factors
are the same variable, and the parabola gives a better constant (`squareConst`).

## Main statements

* `ProductLine.mulConst_le`: `d x + e y + mulConst ≤ A x y` on the box, whatever `d` and `e`.
* `ProductLine.squareConst_le`: `d x + squareConst ≤ A x²` on the interval, whatever `d`.

## References

* G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Mathematical Programming 10, 1976.
* Z. Shi et al., *Robustness verification for transformers*, ICLR 2020, arXiv:2002.06622.

## Tags

bilinear, product, McCormick envelope, linear relaxation, attention

## Summary

- Contents: planes below a product of two variables of a box, and lines below a square
- Results: **the planes lie below the product at every real point of the box, for any slopes**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace ProductLine

/-- A function linear on an interval is at least a number that it reaches at both ends. -/
lemma linear_low {m n l u z k : ℝ} (h1 : l ≤ z) (h2 : z ≤ u) (hl : k ≤ m * l + n)
    (hu : k ≤ m * u + n) : k ≤ m * z + n := by
  rcases le_total 0 m with hm | hm
  · linarith [mul_le_mul_of_nonneg_left h1 hm]
  · linarith [mul_le_mul_of_nonpos_left h2 hm]

/-- **A product over a box, with any slopes**: `d x + e y + mulConst A d e l u m v ≤ A x y` for `x`
in `[l, u]` and `y` in `[m, v]`. -/
theorem mulConst_le {A d e l u m v : ℚ} {x y : ℝ} (hx1 : (l : ℝ) ≤ x) (hx2 : x ≤ u)
    (hy1 : (m : ℝ) ≤ y) (hy2 : y ≤ v) :
    d * x + e * y + mulConst A d e l u m v ≤ A * (x * y) := by
  have c1 : (mulConst A d e l u m v : ℝ) ≤ A * l * m - d * l - e * m := by
    exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
  have c2 : (mulConst A d e l u m v : ℝ) ≤ A * l * v - d * l - e * v := by
    exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
  have c3 : (mulConst A d e l u m v : ℝ) ≤ A * u * m - d * u - e * m := by
    exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
  have c4 : (mulConst A d e l u m v : ℝ) ≤ A * u * v - d * u - e * v := by
    exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
  generalize (mulConst A d e l u m v : ℝ) = k at *
  -- at each end of `x` the difference is linear in `y`, then it is linear in `x`
  have a := linear_low (m := A * l - e) (n := -(d * l)) (k := k) hy1 hy2 (by linarith) (by linarith)
  have b := linear_low (m := A * u - e) (n := -(d * u)) (k := k) hy1 hy2 (by linarith) (by linarith)
  have := linear_low (m := A * y - d) (n := -(e * y)) (k := k) hx1 hx2 (by linarith) (by linarith)
  linarith

/-- **A square over an interval, with any slope**: `d x + squareConst A d l u ≤ A x²` for `x` in
`[l, u]`. -/
theorem squareConst_le {A d l u : ℚ} {x : ℝ} (h1 : (l : ℝ) ≤ x) (h2 : x ≤ u) :
    d * x + squareConst A d l u ≤ A * (x * x) := by
  unfold squareConst
  split_ifs with h
  · have hA : (0 : ℝ) < A := by exact_mod_cast h.1
    have e : (A : ℝ) * (x * x) - d * x + d * d / (4 * A) = (2 * A * x - d) ^ 2 / (4 * A) := by
      field_simp; ring
    have : 0 ≤ (2 * (A : ℝ) * x - d) ^ 2 / (4 * A) := by positivity
    push_cast
    rw [neg_div]; linarith
  · have c1 : ((min (A * l * l - d * l) (A * u * u - d * u) : ℚ) : ℝ) ≤ A * l * l - d * l := by
      exact_mod_cast min_le_left _ _
    have c2 : ((min (A * l * l - d * l) (A * u * u - d * u) : ℚ) : ℝ) ≤ A * u * u - d * u := by
      exact_mod_cast min_le_right _ _
    generalize ((min (A * l * l - d * l) (A * u * u - d * u) : ℚ) : ℝ) = k at *
    rcases le_or_gt (A : ℝ) 0 with hA | hA
    · -- concave: above its chord
      have h3 := linear_low (m := A * (l + u) - d) (n := -(A * l * u)) (k := k) h1 h2
        (by linarith) (by linarith)
      have h4 : 0 ≤ -(A : ℝ) * ((x - l) * (u - x)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      nlinarith
    · -- convex, and least at an end
      have hA' : 0 < A := by exact_mod_cast hA
      rcases le_or_gt d (2 * A * l) with h3 | h3
      · have h3' : (d : ℝ) ≤ 2 * A * l := by exact_mod_cast h3
        have h4 : 0 ≤ (x - l) * (A * (x + l) - d) :=
          mul_nonneg (by linarith) (by nlinarith)
        nlinarith
      · have h5 : 2 * A * u ≤ d := by
          by_contra h6; exact h ⟨hA', h3, not_le.1 h6⟩
        have h5' : 2 * (A : ℝ) * u ≤ d := by exact_mod_cast h5
        have h4 : 0 ≤ (u - x) * (d - A * (x + u)) :=
          mul_nonneg (by linarith) (by nlinarith)
        nlinarith

end ProductLine

end NeuralNet

end Englib
