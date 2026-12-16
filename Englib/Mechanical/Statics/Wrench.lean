/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.RatAbs
public import Englib.Mechanical.Statics.Wrench.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Static equilibrium of systems of wrenches (3D)

A **wrench** is a force `F` and a moment `M` acting at a point `p` of
space: nodal loads, resultants of member loads and support reactions of a
3D frame are all wrenches. A system of wrenches is in equilibrium when its
resultant force and its resultant moment about the origin vanish:

* `Σ F = 0`,
* `Σ (p × F + M) = 0`.

Results of finite element solvers are floating-point numbers, so the
residuals are checked against explicit tolerances `τ_F` (each force
component) and `τ_M` (each moment component about the origin). The key fact
an engineer uses, moment balance about **any** point, is proved with the
tolerance it inherits: `|M_A| ≤ τ_M + (|A_j| + |A_k|) τ_F` componentwise.

## Main definitions

* `cross3 a b`: the cross product in `K³`.
* `Wrench K`: point, force, moment.
* `resultant ws`, `momentAbout A ws`.
* `Balanced τF τM ws` (decidable over `ℚ`).

## Main statements

* `momentAbout_eq`: `M_A = M_O − A × Σ F` (transfer of moments).
* `Balanced.abs_momentAbout_le`: moment balance about any point `A`, with
  the propagated tolerance; `Balanced.momentAbout_eq_zero` in the exact case.
* `cross3_self`, `cross3_add`, `cross3_smul_right`: algebra of the cross
  product used above.

## Implementation notes

Only rigid-body statics: no constitutive law, no deformations. Applied loads
and reactions are both wrenches; which is which only matters for reporting.

## Tags

statics, equilibrium, wrench, moment, reactions, frame

## Summary

- Contents: 3D wrench systems (force and moment at a point)
- Results: moment balance about **any** point from balance about the origin, with tolerance
  propagation

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

open Finset

namespace Englib

variable {K : Type}

section Ring

variable [CommRing K]

/-- The cross product in `K³`. -/
def cross3 (a b : Fin 3 → K) : Fin 3 → K :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cross3_sub_left (a c b : Fin 3 → K) : cross3 (a - c) b = cross3 a b - cross3 c b := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_sum_right {ι : Type} (s : Finset ι) (a : Fin 3 → K) (b : ι → Fin 3 → K) :
    cross3 a (∑ x ∈ s, b x) = ∑ x ∈ s, cross3 a (b x) := by
  funext i
  fin_cases i <;> simp [cross3, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]

variable {n : ℕ}

/-- Resultant force `Σ F`. -/
def resultant (ws : Fin n → Wrench K) : Fin 3 → K := ∑ i, (ws i).force

/-- Resultant moment about the point `A`: `Σ ((p − A) × F + M)`. -/
def momentAbout (A : Fin 3 → K) (ws : Fin n → Wrench K) : Fin 3 → K :=
  ∑ i, (cross3 ((ws i).point - A) (ws i).force + (ws i).moment)

/-- **Transfer of moments**: `M_A = M_O − A × Σ F`. -/
theorem momentAbout_eq (A : Fin 3 → K) (ws : Fin n → Wrench K) :
    momentAbout A ws = momentAbout 0 ws - cross3 A (resultant ws) := by
  simp only [momentAbout, resultant, sub_zero, cross3_sum_right, cross3_sub_left]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

end Ring

section Order

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- The wrench system is in equilibrium within `τF` (each component of the
resultant force) and `τM` (each component of the moment about the origin). -/
def Balanced (τF τM : K) (ws : Fin n → Wrench K) : Prop :=
  (∀ k, |resultant ws k| ≤ τF) ∧ ∀ k, |momentAbout 0 ws k| ≤ τM

instance (τF τM : K) (ws : Fin n → Wrench K) : Decidable (Balanced τF τM ws) := by
  unfold Balanced; infer_instance

/-- **Moment balance about any point**, with the tolerance it inherits:
component `k` of `M_A` is at most `τM + (|A j| + |A l|) τF`, where `j`, `l`
are the two other axes (bounded here by `|A 0| + |A 1| + |A 2|`). -/
theorem Balanced.abs_momentAbout_le {τF τM : K} {ws : Fin n → Wrench K}
    (h : Balanced τF τM ws) (A : Fin 3 → K) (k : Fin 3) :
    |momentAbout A ws k| ≤ τM + (|A 0| + |A 1| + |A 2|) * τF := by
  rw [momentAbout_eq]
  have hF := h.1
  have hM := h.2 k
  have hτ : 0 ≤ τF := le_trans (abs_nonneg _) (hF 0)
  set R := resultant ws
  have key : |cross3 A R k| ≤ (|A 0| + |A 1| + |A 2|) * τF := by
    have b : ∀ i j : Fin 3, |A i * R j| ≤ |A i| * τF := fun i j => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hF j) (abs_nonneg _)
    have h0 : cross3 A R 0 = A 1 * R 2 - A 2 * R 1 := rfl
    have h1 : cross3 A R 1 = A 2 * R 0 - A 0 * R 2 := rfl
    have h2 : cross3 A R 2 = A 0 * R 1 - A 1 * R 0 := rfl
    have hA := abs_nonneg (A 0)
    have hB := abs_nonneg (A 1)
    have hC := abs_nonneg (A 2)
    fin_cases k
    · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, h0]
      linarith [abs_sub (A 1 * R 2) (A 2 * R 1), b 1 2, b 2 1, mul_nonneg hA hτ]
    · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, h1]
      linarith [abs_sub (A 2 * R 0) (A 0 * R 2), b 2 0, b 0 2, mul_nonneg hB hτ]
    · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, h2]
      linarith [abs_sub (A 0 * R 1) (A 1 * R 0), b 0 1, b 1 0, mul_nonneg hC hτ]
  simp only [Pi.sub_apply]
  calc |momentAbout 0 ws k - cross3 A R k| ≤ |momentAbout 0 ws k| + |cross3 A R k| :=
        abs_sub _ _
    _ ≤ τM + (|A 0| + |A 1| + |A 2|) * τF := add_le_add hM key

/-- In the exact case, the moment about every point vanishes. -/
theorem Balanced.momentAbout_eq_zero {ws : Fin n → Wrench K} (h : Balanced 0 0 ws)
    (A : Fin 3 → K) : momentAbout A ws = 0 := by
  funext k
  have := h.abs_momentAbout_le A k
  simp only [mul_zero, add_zero] at this
  exact abs_nonpos_iff.1 this

end Order

namespace Wrench

/-- The checker's cross product is `cross3`. -/
theorem cross3Q_eq (a b : Fin 3 → ℚ) (k : Fin 3) : cross3Q a b k = cross3 a b k := by
  fin_cases k <;> rfl

/-- The checker's resultant is `resultant`. -/
theorem resultantQ_eq {n : ℕ} (ws : Fin n → Wrench ℚ) (k : Fin 3) :
    resultantQ ws k = resultant ws k := by
  simp [resultantQ, resultant, Fin.sum_ofFn, Finset.sum_apply]

/-- The checker's moment is `momentAbout`. -/
theorem momentAboutQ_eq {n : ℕ} (A : Fin 3 → ℚ) (ws : Fin n → Wrench ℚ) (k : Fin 3) :
    momentAboutQ A ws k = momentAbout A ws k := by
  simp only [momentAboutQ, momentAbout, Fin.sum_ofFn, Finset.sum_apply, Pi.add_apply,
    cross3Q_eq]
  rfl

/-- The checker's check (`BalancedQ`, over `ℚ` without Mathlib) is `Balanced`. -/
theorem balancedQ_iff {n : ℕ} (τF τM : ℚ) (ws : Fin n → Wrench ℚ) :
    BalancedQ τF τM ws ↔ Balanced τF τM ws := by
  simp only [BalancedQ, Balanced, Rat.abs_eq_abs, resultantQ_eq, momentAboutQ_eq]
  rfl

end Wrench

end Englib
