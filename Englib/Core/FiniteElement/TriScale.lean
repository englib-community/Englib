/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TriGoal

/-!
# The answer of a linear problem scales with its load and its coefficient

For `−div (a ∇u) = f` on a mesh of triangles, with `u = 0` on the fixed sides: with the load `l f`
and the coefficient `k a`, the solution is `(l / k) u`. So one computation gives the answer
for every load and every coefficient of the same shape.

## Main definitions

* `HyperTri.Mesh.scale`: the problem with its load times `l` and its coefficient times `k`.
* `HyperTri.Sol.unscale`: a solution of the problem from a solution of the scaled one.

## Main statements

* `HyperTri.Sol.goal_scale`: **a quantity of the scaled problem is `l / k` times that of the
  problem**.

## Summary

- Contents: scaling of the load and the coefficient on triangle meshes
- Results: **the answer is proportional to the load and inversely proportional to the coefficient**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib.HyperTri

/-- The problem with its load times `l` and its coefficient `a` times `k`. -/
def Mesh.scale (M : Mesh) (l k : ℚ) : Mesh :=
  { M with a := fun j => k * M.a j, f := fun j => Poly2.smul l (M.f j) }

/-- Scaling keeps the triangles. -/
lemma Mesh.scale_T (M : Mesh) (l k : ℚ) (j : ℕ) : (M.scale l k).T j = M.T j := rfl

/-- A multiple of a linear map, at a point. -/
lemma smul_at (c : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) : (c • L) w = c * L w := by simp

/-- The problem scales: no term in `u` itself, no load on the slope, `0` on the fixed sides. -/
structure Mesh.Scales (M : Mesh) : Prop where
  /-- No term in `u`. -/
  c : ∀ k < M.n, M.c k = 0
  /-- No load on the slope along `x`. -/
  fx : ∀ k < M.n, M.fx k = []
  /-- No load on the slope along `y`. -/
  fy : ∀ k < M.n, M.fy k = []
  /-- The fixed value is `0`. -/
  g : ∀ z, Poly2.ev M.g z = 0

namespace Sol

variable {M : Mesh} {l k : ℚ}

/-- **A solution of the problem, from one of the scaled problem**: `(k / l) u`. -/
noncomputable def unscale (S : Sol (M.scale l k)) (h : M.Scales) (hl : l ≠ 0) : Sol M where
  u z := (k / l : ℝ) * S.u z
  u' z := (k / l : ℝ) • S.u' z
  cont j hj := (S.cont j hj).const_mul _
  diff j hj z hz := (S.diff j hj z hz).const_mul _
  intx j hj := by
    simpa [Mesh.scale_T, IntegrableOn] using (S.intx j hj).const_mul (k / l : ℝ)
  inty j hj := by
    simpa [Mesh.scale_T, IntegrableOn] using (S.inty j hj).const_mul (k / l : ℝ)
  sqx j hj := by
    simpa [Mesh.scale_T, IntegrableOn, mul_pow] using (S.sqx j hj).const_mul ((k / l : ℝ) ^ 2)
  sqy j hj := by
    simpa [Mesh.scale_T, IntegrableOn, mul_pow] using (S.sqy j hj).const_mul ((k / l : ℝ) ^ 2)
  fixed j hj i hi hk t ht := by
    have := S.fixed j hj i hi hk t ht
    rw [show S.u (M.seg j i t) = Poly2.ev M.g (M.seg j i t) from this, h.g, mul_zero]
  weak v v' hv := by
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    have hw := S.weak v v' ⟨hv.cont, hv.diff, hv.intx, hv.inty, hv.sqx, hv.sqy, hv.shared, hv.fixed⟩
    have e1 : ∀ j ∈ Finset.range M.n, ∫ z in M.T j,
        ((M.a j : ℝ) * (((k / l : ℝ) • S.u' z) (1, 0) * v' j z (1, 0) +
          ((k / l : ℝ) • S.u' z) (0, 1) * v' j z (0, 1)) +
          (M.c j : ℝ) * ((k / l : ℝ) * S.u z) * v j z) =
        (1 / l : ℝ) * ∫ z in (M.scale l k).T j,
          (((M.scale l k).a j : ℝ) * (S.u' z (1, 0) * v' j z (1, 0) +
            S.u' z (0, 1) * v' j z (0, 1)) + ((M.scale l k).c j : ℝ) * S.u z * v j z) := by
      intro j hj
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      have hc : M.c j = 0 := h.c j (Finset.mem_range.1 hj)
      simp only [Mesh.scale, hc, smul_at]
      push_cast
      ring
    have e2 : ∀ j ∈ Finset.range M.n, ∫ z in M.T j, (Poly2.ev (M.f j) z * v j z +
        (Poly2.ev (M.fx j) z * v' j z (1, 0) + Poly2.ev (M.fy j) z * v' j z (0, 1))) =
        (1 / l : ℝ) * ∫ z in (M.scale l k).T j, (Poly2.ev ((M.scale l k).f j) z * v j z +
          (Poly2.ev ((M.scale l k).fx j) z * v' j z (1, 0) +
            Poly2.ev ((M.scale l k).fy j) z * v' j z (0, 1))) := by
      intro j hj
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      have hx := h.fx j (Finset.mem_range.1 hj)
      have hy := h.fy j (Finset.mem_range.1 hj)
      simp only [Mesh.scale, hx, hy, Poly2.ev_smul, Poly2.ev]
      field_simp
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg _ hw

/-- **A quantity of the scaled problem is `l / k` times that of the problem.** -/
theorem goal_scale (S : Sol (M.scale l k)) (h : M.Scales) (hl : l ≠ 0) (hk : k ≠ 0) (D : Mesh) :
    S.goal D = (l / k : ℝ) * (S.unscale h hl).goal D := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold goal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [unscale, smul_at]
  field_simp

end Sol

end Englib.HyperTri
