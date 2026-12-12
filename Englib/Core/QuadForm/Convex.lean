/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.QuadForm
public import Mathlib.Analysis.Convex.Hull

/-!
# Sublevel sets of a positive semidefinite quadratic form are convex

When `xᵀ P x ≥ 0` for every `x`, the set `{x | xᵀ P x ≤ c}` is convex (an ellipsoid, or a
cylinder when `P` is singular). So a property shown for a few points of it, for instance the
corners of a box of starting states, holds for every point of their convex hull.

## Main statements

* `quadForm_convex_comb`: `q(θa + ηb) = θ q(a) + η q(b) − θη q(a − b)` when `θ + η = 1`.
* `convex_quadForm_le`: the sublevel set is convex.
* `quadForm_le_of_mem_convexHull`: a bound at the points of `S` holds on `convexHull S`.
* `quadForm_map_ratCast`: the form commutes with the cast from `ℚ`.

## Implementation notes

No symmetry of `P` is needed: only `xᵀ P x ≥ 0` for every `x`. Over any ordered field.

## Tags

quadratic form, convex, convex hull, ellipsoid
-/

@[expose] public section

open Matrix

namespace Englib

variable {K σ : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype σ]

/-- **Convex combination of a quadratic form**: when `θ + η = 1`,
`q(θa + ηb) = θ q(a) + η q(b) − θη q(a − b)`, for any square matrix `P`. -/
theorem quadForm_convex_comb (P : Matrix σ σ K) (a b : σ → K) {θ η : K} (h : θ + η = 1) :
    quadForm P (θ • a + η • b) =
      θ * quadForm P a + η * quadForm P b - θ * η * quadForm P (a - b) := by
  have hη : η = 1 - θ := by linear_combination h
  subst hη
  simp only [quadForm, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **The sublevel sets of a positive semidefinite form are convex**: if `xᵀ P x ≥ 0` for
every `x`, then `{x | xᵀ P x ≤ c}` is convex. -/
theorem convex_quadForm_le {P : Matrix σ σ K} (hpsd : ∀ z, 0 ≤ quadForm P z) (c : K) :
    Convex K {x : σ → K | quadForm P x ≤ c} := by
  intro a ha b hb θ η hθ hη hsum
  change quadForm P a ≤ c at ha
  change quadForm P b ≤ c at hb
  change quadForm P (θ • a + η • b) ≤ c
  rw [quadForm_convex_comb P a b hsum]
  have h1 := add_le_add (mul_le_mul_of_nonneg_left ha hθ) (mul_le_mul_of_nonneg_left hb hη)
  rw [← add_mul, hsum, one_mul] at h1
  have h2 := mul_nonneg (mul_nonneg hθ hη) (hpsd (a - b))
  linarith

/-- **A bound at a few points holds on their convex hull**: if `xᵀ P x ≥ 0` for every `x` and
`sᵀ P s ≤ c` for every `s ∈ S`, then `xᵀ P x ≤ c` for every `x` in the convex hull of `S`. -/
theorem quadForm_le_of_mem_convexHull {P : Matrix σ σ K} (hpsd : ∀ z, 0 ≤ quadForm P z)
    {c : K} {S : Set (σ → K)} (hS : ∀ s ∈ S, quadForm P s ≤ c) {x : σ → K}
    (hx : x ∈ convexHull K S) : quadForm P x ≤ c :=
  convexHull_min (fun s hs => hS s hs) (convex_quadForm_le hpsd c) hx

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Casting from `ℚ`**: `(x : K)ᵀ (P : K) (x : K) = ((xᵀ P x : ℚ) : K)`, for any field of
characteristic zero (for instance `ℝ`). -/
theorem quadForm_map_ratCast [CharZero K] (P : Matrix σ σ ℚ) (x : σ → ℚ) :
    quadForm (P.map (Rat.cast : ℚ → K)) (fun i => (x i : K)) = ((quadForm P x : ℚ) : K) := by
  simp [quadForm, dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]

end Englib
