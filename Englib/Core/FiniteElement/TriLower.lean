/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TriLower.Defs
public import Englib.Core.FiniteElement.TriGoal

/-!
# A proved lower bound on the error of finite elements on triangles, and the effectivity of an
# error estimate

`Englib.Core.FiniteElement.Tri` proves an **upper** bound on the energy of the error of a finite
element solution `u_h`: `E = Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ η²` (Prager–Synge). This
module proves a **lower** bound, so that the true error lies in a proved interval.

The lower bound: take any test function `w`, a polynomial on each triangle, the same on both
sides of every shared side and 0 on the fixed sides. The weak form of the model gives, for every
solution `u`, `Σ ∫ (a ∇e · ∇w + c e w) = r`, where `e = u − u_h` and
`r = Σ ∫ (f w + F · ∇w − a ∇u_h · ∇w − c u_h w)` is computed exactly from the data. The
Cauchy–Schwarz inequality for the energy product then gives `r² ≤ E · N`, with
`N = Σ ∫ (a |∇w|² + c w²)`. So `E ≥ r² / N`. A good `w` is an approximation of the error
itself, such as the correction from a richer finite element space (edge and interior bubbles);
the bound is then close to the true error.

**Effectivity of an estimate.** Many programs report an error *estimate* that is not a bound,
such as the Zienkiewicz–Zhu estimate: a smoothed ("recovered") flux `σ*`, continuous across the
triangles, gives `η*² = Σ ∫ |σ* − a ∇u_h|² / a`. Its effectivity index is `θ = η* / √E`; a good
estimate has `θ` near 1. `η*²` is the same integral as `η²` with an unbalanced flux, so the
checker computes it exactly. With `lo² ≤ E ≤ tol²`, the effectivity lies in `[η* / tol, η* / lo]`,
a proved range for an estimate that by itself proves nothing.

## Main definitions

* `Mesh.testOk`: `w` is a test function. `Mesh.lowerRes`, `Mesh.lowerNorm`: `r` and `N`.

## Main statements

* `Sol.res_sq_le`: **`r² ≤ E · N`**.
* `Sol.lower_le`: **`lo² ≤ E`** whenever `0 < r` and `lo² N ≤ r²`.
* `Mesh.lowerResPar_le`, `Mesh.lowerNorm_le`, `Mesh.recDownPar_le`: the rounded sums the checker
  computes are on the safe side.

## Implementation notes

The lower bound needs no balanced flux and no check of the mesh beyond `Mesh.ok` (which also
gives `a > 0` and `c ≥ 0`). It holds for every solution in the sense of `HyperTri.Sol`.

## Summary

- Contents: a lower bound on the energy of the error of finite elements on triangles; the
  effectivity of an error estimate such as Zienkiewicz–Zhu
- Results: **the energy of the error is at least `r² / N`** for any test function; with the
  upper bound, **a proved range for the effectivity index of any estimate**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

open Poly2 DivTri PolyTri

namespace HyperTri

namespace Mesh

variable (M : Mesh)

/-- The residual `r = Σ ∫ (f w + F · ∇w − a ∇u_h · ∇w − c u_h w)`, computed with fractions. -/
def lowerRes (w : ℕ → List (List ℚ)) : ℚ :=
  ∑ k ∈ Finset.range M.n, intTri (M.resPoly w k) (M.p k 0) (M.p k 1) (M.p k 2)

/-- The energy `N = Σ ∫ (a |∇w|² + c w²)` of `w`, computed with fractions. -/
def lowerNorm (w : ℕ → List (List ℚ)) : ℚ :=
  ∑ k ∈ Finset.range M.n, intTri (M.normPoly w k) (M.p k 0) (M.p k 1) (M.p k 2)

lemma downBits_le (x : ℚ) : downBits x ≤ x := by
  unfold downBits; linarith [le_upBits (-x)]

/-- The checker's rounded residual is at most `r`. -/
theorem lowerResPar_le (w : ℕ → List (List ℚ)) : M.lowerResPar w ≤ M.lowerRes w := by
  rw [lowerResPar, Par.sum_range]
  exact Finset.sum_le_sum fun _ _ => downBits_le _

/-- The checker's rounded energy of `w` is at least `N`. -/
theorem lowerNorm_le (w : ℕ → List (List ℚ)) : M.lowerNorm w ≤ M.lowerNormPar w := by
  rw [lowerNormPar, Par.sum_range]
  exact Finset.sum_le_sum fun _ _ => le_upBits _

/-- The checker's estimate of a recovered flux, rounded down, is at most the exact one. -/
theorem recDownPar_le (rsx rsy : ℕ → List (List ℚ)) :
    M.recDownPar rsx rsy ≤ (M.withFlux rsx rsy).eta2 := by
  rw [recDownPar, Par.sum_range, eta2]
  exact Finset.sum_le_sum fun _ _ => downBits_le _

/-- What `testOk` says about one side, for real numbers. -/
lemma testFacts {w : ℕ → List (List ℚ)} (hw : M.testOk w = true) {k : ℕ} (hk : k < M.n)
    {i : ℕ} (hi : i < 3) :
    (M.kind k i = 0 → ∀ t : ℝ, ev (w k) (M.seg k i t) = ev (w (M.nbr k i).1) (M.seg k i t)) ∧
      (M.kind k i = 2 → ∀ t : ℝ, ev (w k) (M.seg k i t) = 0) := by
  have h3 : (M.testSideOk w k 0 && M.testSideOk w k 1 && M.testSideOk w k 2) = true := by
    simp only [testOk, List.all_eq_true, List.mem_range] at hw
    exact hw k hk
  have hs : M.testSideOk w k i = true := by
    simp only [Bool.and_eq_true] at h3
    interval_cases i
    · exact h3.1.1
    · exact h3.1.2
    · exact h3.2
  refine ⟨fun h0 t => ?_, fun h2 t => ?_⟩
  · rw [testSideOk, ite_eq_left h0] at hs
    have := ev_z1 hs t
    rw [ev_onSide, ev_sub2] at this
    exact sub_eq_zero.1 this
  · rw [testSideOk, ite_eq_right (show M.kind k i ≠ 0 by omega), ite_eq_left h2] at hs
    have := ev_z1 hs t
    rw [ev_onSide] at this
    exact this

end Mesh

namespace Sol

variable {M : Mesh} (S : Sol M) {w : ℕ → List (List ℚ)}

/-- The energy of the error is not negative. -/
lemma energy_nonneg (h : M.ok = true) : 0 ≤ S.energy := by
  refine Finset.sum_nonneg fun k hk => setIntegral_nonneg (M.T_meas k) fun z _ => ?_
  have F := M.facts h (Finset.mem_range.1 hk)
  have ha := F.a_pos
  have hc := F.c_nonneg
  positivity

/-- `N` as a sum of integrals. -/
lemma lowerNorm_eq (h : M.ok = true) :
    (M.lowerNorm w : ℝ) = ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
      ((M.a k : ℝ) * (ev (dx (w k)) z ^ 2 + ev (dy (w k)) z ^ 2) +
        (M.c k : ℝ) * ev (w k) z ^ 2) := by
  rw [Mesh.lowerNorm, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← ev_intTri (Finset.mem_range.1 hk) h]
  refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
  simp only [Mesh.normPoly, ev_add, ev_smul, ev_mul]
  ring

/-- `N` is not negative. -/
lemma lowerNorm_nonneg (h : M.ok = true) : (0 : ℝ) ≤ M.lowerNorm w := by
  rw [lowerNorm_eq h]
  refine Finset.sum_nonneg fun k hk => setIntegral_nonneg (M.T_meas k) fun z _ => ?_
  have F := M.facts h (Finset.mem_range.1 hk)
  have ha := F.a_pos
  have hc := F.c_nonneg
  positivity

/-- The error tested with `w`: `Σ ∫ (a ∇e · ∇w + c e w) = r`, from the weak form. -/
lemma cross_eq (h : M.ok = true) (hw : M.testOk w = true) :
    ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
      ((M.a k : ℝ) * (ev (dx (w k)) z * S.ex k z + ev (dy (w k)) z * S.ey k z) +
        (M.c k : ℝ) * ev (w k) z * S.e k z) = (M.lowerRes w : ℝ) := by
  -- `w` is a test function.
  have adm : Adm M (fun k => Poly2.ev (w k)) (fun k z => Mesh.dP (w k) z) := by
    refine ⟨fun k _ => (Poly2.continuous_ev _).continuousOn, fun k _ z _ => hasFDerivAt_ev _ z,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; simp only [Mesh.dP_10]; exact M.int_cont (Poly2.continuous_ev _).continuousOn
    · intro k _; simp only [Mesh.dP_01]; exact M.int_cont (Poly2.continuous_ev _).continuousOn
    · intro k _; simp only [Mesh.dP_10]
      exact M.int_cont ((Poly2.continuous_ev _).pow 2).continuousOn
    · intro k _; simp only [Mesh.dP_01]
      exact M.int_cont ((Poly2.continuous_ev _).pow 2).continuousOn
    · intro k hk i hi h0 t _
      exact (M.testFacts hw hk hi).1 h0 t
    · intro k hk i hi h2 t _
      exact (M.testFacts hw hk hi).2 h2 t
  have wk := S.weak _ _ adm
  simp only [Mesh.dP_10, Mesh.dP_01] at wk
  -- Names for the pieces.
  set Bu : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (M.a k : ℝ) * (S.u' z (1, 0) * ev (dx (w k)) z + S.u' z (0, 1) * ev (dy (w k)) z) +
      (M.c k : ℝ) * S.u z * ev (w k) z
  set Fw : ℕ → ℝ × ℝ → ℝ := fun k z => ev (M.f k) z * ev (w k) z +
    (ev (M.fx k) z * ev (dx (w k)) z + ev (M.fy k) z * ev (dy (w k)) z)
  have iBu : ∀ k < M.n, IntegrableOn (Bu k) (M.T k) := fun k hk => by
    have h1 := (M.int_mul (S.intx k hk) (dx (w k))).add (M.int_mul (S.inty k hk) (dy (w k)))
    have h2 := M.int_cont ((S.cont k hk).mul (Poly2.continuous_ev (w k)).continuousOn)
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Bu]; ring
  have iP : ∀ k p, IntegrableOn (fun z => Poly2.ev p z) (M.T k) := fun k p =>
    M.int_cont (Poly2.continuous_ev p).continuousOn
  have iFw : ∀ k, IntegrableOn (Fw k) (M.T k) := fun k =>
    M.int_cont (((Poly2.continuous_ev _).mul (Poly2.continuous_ev _)).add
      (((Poly2.continuous_ev _).mul (Poly2.continuous_ev _)).add
        ((Poly2.continuous_ev _).mul (Poly2.continuous_ev _)))).continuousOn
  -- Per triangle: the integrand is `Bu − Fw + resPoly`.
  have per : ∀ k < M.n, ∫ z in M.T k,
      ((M.a k : ℝ) * (ev (dx (w k)) z * S.ex k z + ev (dy (w k)) z * S.ey k z) +
        (M.c k : ℝ) * ev (w k) z * S.e k z) =
      (∫ z in M.T k, Bu k z) - (∫ z in M.T k, Fw k z) +
        (intTri (M.resPoly w k) (M.p k 0) (M.p k 1) (M.p k 2) : ℝ) := by
    intro k hk
    have a1 : IntegrableOn (fun z => Bu k z - Fw k z) (M.T k) := (iBu k hk).sub (iFw k)
    rw [← ev_intTri hk h, ← integral_sub (iBu k hk) (iFw k), ← integral_add a1 (iP k _)]
    refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
    simp only [Mesh.resPoly, Mesh.ev_sub2, ev_add, ev_mul, ev_smul, Bu, Fw, Sol.e, Sol.ex,
      Sol.ey]
    ring
  rw [Finset.sum_congr rfl fun k hk => per k (Finset.mem_range.1 hk),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Mesh.lowerRes, Rat.cast_sum]
  have z1 : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bu k z =
      ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Fw k z := wk
  rw [z1, sub_self, zero_add]

/-- For every `λ > 0`, `|r| ≤ (λ E + N / λ) / 2`. -/
lemma abs_res_le (h : M.ok = true) (hw : M.testOk w = true) {lam : ℝ} (hl : 0 < lam) :
    |((M.lowerRes w : ℚ) : ℝ)| ≤ (lam * S.energy + (M.lowerNorm w : ℝ) / lam) / 2 := by
  rw [← S.cross_eq h hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Sol.energy, lowerNorm_eq h, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have F := M.facts h hk
  have iW : IntegrableOn (fun z => (M.a k : ℝ) * (ev (dx (w k)) z ^ 2 + ev (dy (w k)) z ^ 2) +
      (M.c k : ℝ) * ev (w k) z ^ 2) (M.T k) :=
    M.int_cont ((continuous_const.mul (((Poly2.continuous_ev _).pow 2).add
      ((Poly2.continuous_ev _).pow 2))).add
        (continuous_const.mul ((Poly2.continuous_ev _).pow 2))).continuousOn
  have iB : IntegrableOn (fun z => (M.a k : ℝ) * (ev (dx (w k)) z * S.ex k z +
      ev (dy (w k)) z * S.ey k z) + (M.c k : ℝ) * ev (w k) z * S.e k z) (M.T k) := by
    have h1 := (M.int_mul (S.int_ex hk) (dx (w k))).add (M.int_mul (S.int_ey hk) (dy (w k)))
    have h2 := M.int_cont ((Poly2.continuous_ev (w k)).continuousOn.mul (S.e_cont hk))
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul, ← integral_div, ← integral_add, ← integral_div]
  · refine setIntegral_mono_on iB.abs ?_ (M.T_meas k) fun z _ => ?_
    · exact (((S.int_En hk).const_mul lam).add (iW.div_const lam)).div_const 2
    · exact cross_le hl F.a_pos.le F.c_nonneg _ _ _ _ _ _
  · exact (S.int_En hk).const_mul lam
  · exact iW.div_const lam

/-- **`r² ≤ E · N`**: the residual tested with `w` is at most the product of the energies of the
error and of `w` (Cauchy–Schwarz). -/
theorem res_sq_le (h : M.ok = true) (hw : M.testOk w = true) :
    ((M.lowerRes w : ℚ) : ℝ) ^ 2 ≤ S.energy * (M.lowerNorm w : ℝ) := by
  set R : ℝ := (M.lowerRes w : ℝ)
  set N : ℝ := (M.lowerNorm w : ℝ)
  have hE := S.energy_nonneg h
  have hN : 0 ≤ N := lowerNorm_nonneg h
  have hb : ∀ lam : ℝ, 0 < lam → |R| ≤ (lam * S.energy + N / lam) / 2 :=
    fun lam hl => S.abs_res_le h hw hl
  -- Choose `λ`.
  by_cases hR : R = 0
  · rw [hR]; simpa using mul_nonneg hE hN
  have hA : 0 < |R| := abs_pos.2 hR
  rcases hN.eq_or_lt with hN0 | hNp
  · -- `N = 0` would force `R = 0`.
    exfalso
    have := hb (|R| / (S.energy + 1)) (div_pos hA (by linarith))
    rw [← hN0, zero_div, add_zero] at this
    have h1 : |R| / (S.energy + 1) * S.energy ≤ |R| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · have := hb (N / |R|) (div_pos hNp hA)
    rw [div_div_cancel₀ hNp.ne'] at this
    have h3 : |R| ≤ N / |R| * S.energy := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hA.le
    rw [show |R| * (N / |R| * S.energy) = S.energy * N by field_simp] at h4
    rw [← sq_abs]
    nlinarith

/-- **The energy of the error is at least `lo²`**: if `w` is a test function, `0 < r` and
`lo² N ≤ r²`, then `lo² ≤ Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` for every solution `u`. -/
theorem lower_le (h : M.ok = true) (hw : M.testOk w = true) {lo : ℚ} (hr : 0 < M.lowerRes w)
    (hc : lo ^ 2 * M.lowerNorm w ≤ M.lowerRes w ^ 2) : (lo : ℝ) ^ 2 ≤ S.energy := by
  have hs := S.res_sq_le h hw
  have hr' : (0 : ℝ) < M.lowerRes w := by exact_mod_cast hr
  have hc' : (lo : ℝ) ^ 2 * M.lowerNorm w ≤ (M.lowerRes w : ℝ) ^ 2 := by exact_mod_cast hc
  have hE := S.energy_nonneg h
  have hN : (0 : ℝ) ≤ M.lowerNorm w := lowerNorm_nonneg h
  have hNp : (0 : ℝ) < M.lowerNorm w := by
    rcases hN.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hs; nlinarith
    · exact h0
  exact le_of_mul_le_mul_right (hc'.trans hs) hNp

end Sol

end HyperTri

end Englib
