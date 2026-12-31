/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTriLower.Defs
public import Englib.Core.FiniteElement.ElasTri
public import Englib.Core.FiniteElement.TriLower

/-!
# A proved lower bound on the error of plane elasticity, and the effectivity of a stress
# estimate

`Englib.Core.FiniteElement.ElasTri` proves an **upper** bound on the energy of the error of a
finite element displacement `u_h` of plane elasticity, `E = Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ η²`
(the vector form of Prager–Synge, the constitutive relation error). This module proves a
**lower** bound, so that the true error lies in a proved interval.

The lower bound: take any test displacement `w`, a polynomial on each triangle for each part,
the same on both sides of every shared side and 0 where the displacement is fixed. The
principle of virtual work gives, for every true displacement `u`,
`Σ ∫ ε(u − u_h) · C ε(w) = r`, where `r = Σ ∫ (b · w − C ε(u_h) · ε(w)) + (the work of the loads
on the edge on w)` is computed exactly from the data. Since `C` is symmetric and positive
definite, the Cauchy–Schwarz inequality gives `r² ≤ E · N`, with `N = Σ ∫ ε(w) · C ε(w)`. So
`E ≥ r² / N`. A good `w` approximates the error itself (a correction in a richer space).

**Effectivity of a stress estimate.** Structural programs report error *estimates* that are
not bounds, such as the Zienkiewicz–Zhu estimate: a smoothed ("recovered") stress `σ*`,
continuous across the triangles, gives `η*² = Σ ∫ (σ* − C ε(u_h)) · S (σ* − C ε(u_h))` (`S` the
compliance). That is the same integral as `η²` with a stress that need not balance, so the
checker computes it exactly. With `lo² ≤ E ≤ tol²`, the effectivity index `η* / √E` lies in
`[η* / tol, η* / lo]`: a proved range for an estimate that by itself proves nothing.

## Main definitions

* `ElasTri.Mesh.testOk`: `w` is a test displacement. `Mesh.lowerRes`, `Mesh.lowerNorm`: `r`, `N`.

## Main statements

* `ElasTri.Sol.res_sq_le`: **`r² ≤ E · N`**.
* `ElasTri.Sol.lower_le`: **`lo² ≤ E`** whenever `0 < r` and `lo² N ≤ r²`.
* `ElasTri.Mesh.lowerResPar_le`, `Mesh.lowerNorm_le`, `Mesh.recDownPar_le`: the rounded sums the
  checker computes are on the safe side.

## Summary

- Contents: a lower bound on the error of plane elasticity, and the effectivity of a recovered
  stress estimate
- Results: **the energy of the error of a finite element displacement is at least `r² / N`**,
  so a Zienkiewicz–Zhu stress estimate gets a proved effectivity range

## Field

401799 (Mechanical engineering not elsewhere classified)
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace ElasTri

open Poly2 PolyTri

/-! ### Algebra: Cauchy–Schwarz for the work of a material -/

/-- Cauchy–Schwarz for numbers: if `λ² A ∓ 2 λ B + D ≥ 0`, then `|B| ≤ (λ A + D / λ) / 2`. -/
lemma cs_scalar (A B D lam : ℝ) (hl : 0 < lam) (h1 : 0 ≤ lam ^ 2 * A - 2 * lam * B + D)
    (h2 : 0 ≤ lam ^ 2 * A + 2 * lam * B + D) : |B| ≤ (lam * A + D / lam) / 2 := by
  have e : (lam * A + D / lam) / 2 = (lam ^ 2 * A + D) / (2 * lam) := by
    field_simp
  rw [abs_le', e]
  constructor <;> rw [le_div_iff₀ (by positivity)] <;> linarith

/-- The symmetric form of a compliance `S` on two stresses. -/
def qf (s00 s01 s02 s11 s12 s22 y0 y1 y2 z0 z1 z2 : ℝ) : ℝ :=
  s00 * y0 * z0 + s11 * y1 * z1 + s22 * y2 * z2 + s01 * (y0 * z1 + y1 * z0) +
    s02 * (y0 * z2 + y2 * z0) + s12 * (y1 * z2 + y2 * z1)

/-- **Cauchy–Schwarz for the work of a material.** With `C` the stiffness and `S` a symmetric
positive semidefinite matrix such that `S C = I` (entry by entry), the work
`W(a, b) = (C a) · b` has `W(a, a) ≥ 0` and `|W(a, b)| ≤ (λ W(a, a) + W(b, b) / λ) / 2` for every
`λ > 0`. -/
lemma cross_alg (c00 c01 c02 c10 c11 c12 c20 c21 c22 s00 s01 s02 s11 s12 s22 : ℝ)
    (a0 a1 a2 b0 b1 b2 lam : ℝ) (hl : 0 < lam)
    (i00 : s00 * c00 + s01 * c10 + s02 * c20 = 1) (i01 : s00 * c01 + s01 * c11 + s02 * c21 = 0)
    (i02 : s00 * c02 + s01 * c12 + s02 * c22 = 0) (i10 : s01 * c00 + s11 * c10 + s12 * c20 = 0)
    (i11 : s01 * c01 + s11 * c11 + s12 * c21 = 1) (i12 : s01 * c02 + s11 * c12 + s12 * c22 = 0)
    (i20 : s02 * c00 + s12 * c10 + s22 * c20 = 0) (i21 : s02 * c01 + s12 * c11 + s22 * c21 = 0)
    (i22 : s02 * c02 + s12 * c12 + s22 * c22 = 1)
    (hS : ∀ w0 w1 w2 : ℝ, 0 ≤ s00 * w0 ^ 2 + s11 * w1 ^ 2 + s22 * w2 ^ 2 +
      2 * (s01 * w0 * w1 + s02 * w0 * w2 + s12 * w1 * w2)) :
    0 ≤ (c00 * a0 + c01 * a1 + c02 * a2) * a0 + (c10 * a0 + c11 * a1 + c12 * a2) * a1 +
        (c20 * a0 + c21 * a1 + c22 * a2) * a2 ∧
      |(c00 * a0 + c01 * a1 + c02 * a2) * b0 + (c10 * a0 + c11 * a1 + c12 * a2) * b1 +
          (c20 * a0 + c21 * a1 + c22 * a2) * b2| ≤
        (lam * ((c00 * a0 + c01 * a1 + c02 * a2) * a0 + (c10 * a0 + c11 * a1 + c12 * a2) * a1 +
            (c20 * a0 + c21 * a1 + c22 * a2) * a2) +
          ((c00 * b0 + c01 * b1 + c02 * b2) * b0 + (c10 * b0 + c11 * b1 + c12 * b2) * b1 +
            (c20 * b0 + c21 * b1 + c22 * b2) * b2) / lam) / 2 := by
  obtain ⟨y0, hy0⟩ : ∃ y, y = c00 * a0 + c01 * a1 + c02 * a2 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y, y = c10 * a0 + c11 * a1 + c12 * a2 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = c20 * a0 + c21 * a1 + c22 * a2 := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ z, z = c00 * b0 + c01 * b1 + c02 * b2 := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z, z = c10 * b0 + c11 * b1 + c12 * b2 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z, z = c20 * b0 + c21 * b1 + c22 * b2 := ⟨_, rfl⟩
  have ha0 : a0 = s00 * y0 + s01 * y1 + s02 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-a0) * i00 - a1 * i01 - a2 * i02
  have ha1 : a1 = s01 * y0 + s11 * y1 + s12 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-a0) * i10 - a1 * i11 - a2 * i12
  have ha2 : a2 = s02 * y0 + s12 * y1 + s22 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-a0) * i20 - a1 * i21 - a2 * i22
  have hb0 : b0 = s00 * z0 + s01 * z1 + s02 * z2 := by
    rw [hz0, hz1, hz2]; linear_combination (-b0) * i00 - b1 * i01 - b2 * i02
  have hb1 : b1 = s01 * z0 + s11 * z1 + s12 * z2 := by
    rw [hz0, hz1, hz2]; linear_combination (-b0) * i10 - b1 * i11 - b2 * i12
  have hb2 : b2 = s02 * z0 + s12 * z1 + s22 * z2 := by
    rw [hz0, hz1, hz2]; linear_combination (-b0) * i20 - b1 * i21 - b2 * i22
  rw [← hy0, ← hy1, ← hy2, ← hz0, ← hz1, ← hz2]
  have eA : y0 * a0 + y1 * a1 + y2 * a2 = qf s00 s01 s02 s11 s12 s22 y0 y1 y2 y0 y1 y2 := by
    rw [ha0, ha1, ha2]; unfold qf; ring
  have eB : y0 * b0 + y1 * b1 + y2 * b2 = qf s00 s01 s02 s11 s12 s22 y0 y1 y2 z0 z1 z2 := by
    rw [hb0, hb1, hb2]; unfold qf; ring
  have eD : z0 * b0 + z1 * b1 + z2 * b2 = qf s00 s01 s02 s11 s12 s22 z0 z1 z2 z0 z1 z2 := by
    rw [hb0, hb1, hb2]; unfold qf; ring
  have hq : ∀ w0 w1 w2 : ℝ, 0 ≤ qf s00 s01 s02 s11 s12 s22 w0 w1 w2 w0 w1 w2 := by
    intro w0 w1 w2
    have e : qf s00 s01 s02 s11 s12 s22 w0 w1 w2 w0 w1 w2 = s00 * w0 ^ 2 + s11 * w1 ^ 2 +
        s22 * w2 ^ 2 + 2 * (s01 * w0 * w1 + s02 * w0 * w2 + s12 * w1 * w2) := by
      unfold qf; ring
    rw [e]; exact hS w0 w1 w2
  have h1 := hq (lam * y0 - z0) (lam * y1 - z1) (lam * y2 - z2)
  have h2 := hq (lam * y0 + z0) (lam * y1 + z1) (lam * y2 + z2)
  have e1 : qf s00 s01 s02 s11 s12 s22 (lam * y0 - z0) (lam * y1 - z1) (lam * y2 - z2)
      (lam * y0 - z0) (lam * y1 - z1) (lam * y2 - z2) =
      lam ^ 2 * qf s00 s01 s02 s11 s12 s22 y0 y1 y2 y0 y1 y2 -
        2 * lam * qf s00 s01 s02 s11 s12 s22 y0 y1 y2 z0 z1 z2 +
          qf s00 s01 s02 s11 s12 s22 z0 z1 z2 z0 z1 z2 := by
    unfold qf; ring
  have e2 : qf s00 s01 s02 s11 s12 s22 (lam * y0 + z0) (lam * y1 + z1) (lam * y2 + z2)
      (lam * y0 + z0) (lam * y1 + z1) (lam * y2 + z2) =
      lam ^ 2 * qf s00 s01 s02 s11 s12 s22 y0 y1 y2 y0 y1 y2 +
        2 * lam * qf s00 s01 s02 s11 s12 s22 y0 y1 y2 z0 z1 z2 +
          qf s00 s01 s02 s11 s12 s22 z0 z1 z2 z0 z1 z2 := by
    unfold qf; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [eA, eB, eD]
  exact ⟨hq y0 y1 y2, cs_scalar _ _ _ lam hl h1 h2⟩

namespace Mesh

variable (M : Mesh)

/-- **Cauchy–Schwarz for the material of triangle `k`** (checked by `ok`): `0 ≤ W(a, a)` and
`|W(a, b)| ≤ (λ W(a, a) + W(b, b) / λ) / 2` for the work `W = work (C k)` and every `λ > 0`. -/
lemma work_cross (h : M.ok = true) {k : ℕ} (hk : k < M.n) (a b : ℕ → ℝ) {lam : ℝ}
    (hl : 0 < lam) : 0 ≤ work (M.C k) a a ∧
      |work (M.C k) a b| ≤ (lam * work (M.C k) a a + work (M.C k) b b / lam) / 2 := by
  have F := M.facts h hk
  obtain ⟨s10, s20, s21⟩ := Sol.Sm_symm (M := M) k
  have inv : ∀ i < 3, ∀ j < 3, ((M.Sm k i 0 : ℚ) : ℝ) * (M.C k 0 j : ℝ) +
      (M.Sm k i 1 : ℝ) * (M.C k 1 j : ℝ) + (M.Sm k i 2 : ℝ) * (M.C k 2 j : ℝ) =
      if i = j then 1 else 0 := by
    intro i hi j hj
    have := F.inv i hi j hj
    split_ifs at this ⊢ <;> exact_mod_cast this
  have i00 := inv 0 (by norm_num) 0 (by norm_num)
  rw [ite_eq_left rfl] at i00
  have i01 := inv 0 (by norm_num) 1 (by norm_num)
  rw [ite_eq_right (by norm_num)] at i01
  have i02 := inv 0 (by norm_num) 2 (by norm_num)
  rw [ite_eq_right (by norm_num)] at i02
  have i10 := inv 1 (by norm_num) 0 (by norm_num)
  rw [s10, ite_eq_right (by norm_num)] at i10
  have i11 := inv 1 (by norm_num) 1 (by norm_num)
  rw [s10, ite_eq_left rfl] at i11
  have i12 := inv 1 (by norm_num) 2 (by norm_num)
  rw [s10, ite_eq_right (by norm_num)] at i12
  have i20 := inv 2 (by norm_num) 0 (by norm_num)
  rw [s20, s21, ite_eq_right (by norm_num)] at i20
  have i21 := inv 2 (by norm_num) 1 (by norm_num)
  rw [s20, s21, ite_eq_right (by norm_num)] at i21
  have i22 := inv 2 (by norm_num) 2 (by norm_num)
  rw [s20, s21, ite_eq_left rfl] at i22
  have hS : ∀ w0 w1 w2 : ℝ, 0 ≤ (M.Sm k 0 0 : ℝ) * w0 ^ 2 + (M.Sm k 1 1 : ℝ) * w1 ^ 2 +
      (M.Sm k 2 2 : ℝ) * w2 ^ 2 + 2 * ((M.Sm k 0 1 : ℝ) * w0 * w1 + (M.Sm k 0 2 : ℝ) * w0 * w2 +
        (M.Sm k 1 2 : ℝ) * w1 * w2) := fun w0 w1 w2 =>
    quad_nonneg _ _ _ _ _ _ (M.d0 k) (M.d1 k) (M.l21 k) (M.d2 k) w0 w1 w2
      (by exact_mod_cast F.d0_pos) (by exact_mod_cast F.d1_pos) (by exact_mod_cast F.d2_pos)
      (by simp [Mesh.d0]) (by simp only [Mesh.d1]; push_cast; ring)
      (by simp only [Mesh.l21]; push_cast; ring) (by simp only [Mesh.d2]; push_cast; ring)
  have hw : ∀ a b : ℕ → ℝ, work (M.C k) a b =
      ((M.C k 0 0 : ℝ) * a 0 + (M.C k 0 1 : ℝ) * a 1 + (M.C k 0 2 : ℝ) * a 2) * b 0 +
        ((M.C k 1 0 : ℝ) * a 0 + (M.C k 1 1 : ℝ) * a 1 + (M.C k 1 2 : ℝ) * a 2) * b 1 +
        ((M.C k 2 0 : ℝ) * a 0 + (M.C k 2 1 : ℝ) * a 1 + (M.C k 2 2 : ℝ) * a 2) * b 2 := by
    intro a b
    simp only [work, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  rw [hw a a, hw a b, hw b b]
  exact cross_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) lam hl
    i00 i01 i02 i10 i11 i12 i20 i21 i22 hS

/-- The residual `r = Σ resTri`, computed with fractions. -/
def lowerRes (w1 w2 : ℕ → List (List ℚ)) : ℚ :=
  ∑ k ∈ Finset.range M.n, M.resTri w1 w2 k

/-- The energy `N = Σ ∫ ε(w) · C ε(w)` of `w`, computed with fractions. -/
def lowerNorm (w1 w2 : ℕ → List (List ℚ)) : ℚ :=
  ∑ k ∈ Finset.range M.n, intTri (M.normPoly w1 w2 k) (M.p k 0) (M.p k 1) (M.p k 2)

/-- The checker's rounded residual is at most `r`. -/
theorem lowerResPar_le (w1 w2 : ℕ → List (List ℚ)) :
    M.lowerResPar w1 w2 ≤ M.lowerRes w1 w2 := by
  rw [lowerResPar, Par.sum_range]
  exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.downBits_le _

/-- The checker's rounded energy of `w` is at least `N`. -/
theorem lowerNorm_le (w1 w2 : ℕ → List (List ℚ)) :
    M.lowerNorm w1 w2 ≤ M.lowerNormPar w1 w2 := by
  rw [lowerNormPar, Par.sum_range]
  simp only [intTriZ_eq]
  exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _

/-- The checker's estimate of a recovered stress, rounded down, is at most the exact one. -/
theorem recDownPar_le (rxx ryy rxy : ℕ → List (List ℚ)) :
    M.recDownPar rxx ryy rxy ≤ (M.withStress rxx ryy rxy).eta2 := by
  rw [recDownPar, Par.sum_range, eta2]
  simp only [intTriZ_eq]
  exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.downBits_le _

/-- What `testOk` says about one side, for real numbers. -/
lemma testFacts {w1 w2 : ℕ → List (List ℚ)} (hw : M.testOk w1 w2 = true) {k : ℕ}
    (hk : k < M.n) {i : ℕ} (hi : i < 3) :
    (M.kind k i = 0 → ∀ t : ℝ, ev (w1 k) (M.seg k i t) = ev (w1 (M.nbr k i).1) (M.seg k i t) ∧
      ev (w2 k) (M.seg k i t) = ev (w2 (M.nbr k i).1) (M.seg k i t)) ∧
    (M.kind k i ≠ 0 → M.fixX k i = true → ∀ t : ℝ, ev (w1 k) (M.seg k i t) = 0) ∧
    (M.kind k i ≠ 0 → M.fixY k i = true → ∀ t : ℝ, ev (w2 k) (M.seg k i t) = 0) := by
  have h3 : (M.testSideOk w1 w2 k 0 && M.testSideOk w1 w2 k 1 &&
      M.testSideOk w1 w2 k 2) = true := by
    simp only [testOk, List.all_eq_true, List.mem_range] at hw
    exact hw k hk
  have hs : M.testSideOk w1 w2 k i = true := by
    simp only [Bool.and_eq_true] at h3
    interval_cases i
    · exact h3.1.1
    · exact h3.1.2
    · exact h3.2
  have hseg : ∀ t : ℝ, M.seg k i t =
      pt (M.p k i) + t • (pt (M.p k (HyperTri.nx i)) - pt (M.p k i)) := fun t => M.seg_eq k i t
  refine ⟨fun h0 t => ?_, fun h1 hf t => ?_, fun h1 hf t => ?_⟩
  · simp only [testSideOk, h0, ↓reduceIte, Bool.and_eq_true] at hs
    have a := HyperTri.Mesh.ev_z1 hs.1 t
    have b := HyperTri.Mesh.ev_z1 hs.2 t
    rw [ev_onSide, HyperTri.Mesh.ev_sub2] at a b
    rw [hseg]
    exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩
  · simp only [testSideOk, h1, ↓reduceIte, hf, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at hs
    have a := HyperTri.Mesh.ev_z1 hs.1 t
    rw [ev_onSide] at a
    rw [hseg]; exact a
  · simp only [testSideOk, h1, ↓reduceIte, hf, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at hs
    have a := HyperTri.Mesh.ev_z1 hs.2 t
    rw [ev_onSide] at a
    rw [hseg]; exact a

/-- The work of the loads of a side on a polynomial test displacement is `edgeRes`. -/
lemma bd_eq (w1 w2 : ℕ → List (List ℚ)) (k i : ℕ) :
    M.bd k i (fun z => ev (w1 k) z) (fun z => ev (w2 k) z) = (M.edgeRes w1 w2 k i : ℝ) := by
  have hI : ∀ (L : List ℚ) (w : List (List ℚ)),
      ∫ t in (0 : ℝ)..1, Poly.ev L t * ev w (M.seg k i t) =
        ((Poly.integralQ (Poly.mul L (onSide (M.p k i) (M.p k (HyperTri.nx i)) w)) 0 1 : ℚ) :
          ℝ) := by
    intro L w
    rw [Poly.cast_integralQ]
    simp only [Rat.cast_zero, Rat.cast_one, Poly.ev_mul, ev_onSide, M.seg_eq]
  unfold bd edgeRes
  split_ifs <;> simp [hI]

end Mesh

namespace Sol

variable {M : Mesh} (S : Sol M) {w1 w2 : ℕ → List (List ℚ)}

/-- The strain of the test displacement on triangle `k`, as real numbers. -/
noncomputable def wε (w1 w2 : ℕ → List (List ℚ)) (k : ℕ) (z : ℝ × ℝ) : ℕ → ℝ :=
  strain (HyperTri.Mesh.dP (w1 k) z) (HyperTri.Mesh.dP (w2 k) z)

lemma ev_normPoly (k : ℕ) (z : ℝ × ℝ) :
    ev (M.normPoly w1 w2 k) z = work (M.C k) (wε w1 w2 k z) (wε w1 w2 k z) := by
  simp only [Mesh.normPoly, Mesh.epsW, wε, strain, work, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, ev_add, ev_mul, ev_smul, HyperTri.Mesh.dP_10,
    HyperTri.Mesh.dP_01, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
  ring

/-- The energy of the error is not negative. -/
lemma energy_nonneg (h : M.ok = true) : 0 ≤ S.energy :=
  Finset.sum_nonneg fun k hk => setIntegral_nonneg (M.T_meas k) fun z _ =>
    (M.work_cross h (Finset.mem_range.1 hk) (S.ε k z) (S.ε k z) one_pos).1

/-- `N` as a sum of integrals. -/
lemma lowerNorm_eq (h : M.ok = true) :
    (M.lowerNorm w1 w2 : ℝ) = ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
      work (M.C k) (wε w1 w2 k z) (wε w1 w2 k z) := by
  rw [Mesh.lowerNorm, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← integral_tri _ (M.facts h (Finset.mem_range.1 hk)).J_pos]
  exact setIntegral_congr_fun (M.T_meas k) fun z _ => ev_normPoly k z

/-- `N` is not negative. -/
lemma lowerNorm_nonneg (h : M.ok = true) : (0 : ℝ) ≤ M.lowerNorm w1 w2 := by
  rw [lowerNorm_eq h]
  exact Finset.sum_nonneg fun k hk => setIntegral_nonneg (M.T_meas k) fun z _ =>
    (M.work_cross h (Finset.mem_range.1 hk) (wε w1 w2 k z) (wε w1 w2 k z) one_pos).1

/-- The work of the error on `w`, written with the work of the true displacement. -/
lemma work_split (k : ℕ) (z : ℝ × ℝ) :
    work (M.C k) (S.ε k z) (wε w1 w2 k z) =
      work (M.C k) (strain (S.u1' z) (S.u2' z)) (wε w1 w2 k z) -
        (ev (M.bx k) z * ev (w1 k) z + ev (M.by_ k) z * ev (w2 k) z) +
          ev (M.resPoly w1 w2 k) z := by
  simp only [work, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ε, wε, strain, d1_10,
    d1_01, d2_10, d2_01, Mesh.resPoly, Mesh.ceps, Mesh.eps, Mesh.epsW, HyperTri.Mesh.ev_sub2,
    ev_add, ev_mul, ev_smul, HyperTri.Mesh.dP_10, HyperTri.Mesh.dP_01, ↓reduceIte,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
  ring

/-- The error tested with `w`: `Σ ∫ ε(u − u_h) · C ε(w) = r`, from the weak form. -/
lemma cross_eq (h : M.ok = true) (hw : M.testOk w1 w2 = true) :
    ∑ k ∈ Finset.range M.n, ∫ z in M.T k, work (M.C k) (S.ε k z) (wε w1 w2 k z) =
      (M.lowerRes w1 w2 : ℝ) := by
  have adm : Adm M (fun k z => ev (w1 k) z) (fun k z => ev (w2 k) z)
      (fun k z => HyperTri.Mesh.dP (w1 k) z) (fun k z => HyperTri.Mesh.dP (w2 k) z) := by
    refine ⟨fun k _ => (continuous_ev _).continuousOn, fun k _ => (continuous_ev _).continuousOn,
      fun k _ z _ => hasFDerivAt_ev _ z, fun k _ z _ => hasFDerivAt_ev _ z, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; simp only [HyperTri.Mesh.dP_10]; exact M.int_poly k _
    · intro k _; simp only [HyperTri.Mesh.dP_01]; exact M.int_poly k _
    · intro k _; simp only [HyperTri.Mesh.dP_10]; exact M.int_poly k _
    · intro k _; simp only [HyperTri.Mesh.dP_01]; exact M.int_poly k _
    · intro k _; simp only [HyperTri.Mesh.dP_10]
      exact M.int_cont ((continuous_ev _).pow 2).continuousOn
    · intro k _; simp only [HyperTri.Mesh.dP_01]
      exact M.int_cont ((continuous_ev _).pow 2).continuousOn
    · intro k _; simp only [HyperTri.Mesh.dP_10]
      exact M.int_cont ((continuous_ev _).pow 2).continuousOn
    · intro k _; simp only [HyperTri.Mesh.dP_01]
      exact M.int_cont ((continuous_ev _).pow 2).continuousOn
    · intro k hk i hi h0 t _; exact ((M.testFacts hw hk hi).1 h0 t).1
    · intro k hk i hi h0 t _; exact ((M.testFacts hw hk hi).1 h0 t).2
    · intro k hk i hi h1 hf t _; exact (M.testFacts hw hk hi).2.1 (by omega) hf t
    · intro k hk i hi h1 hf t _; exact (M.testFacts hw hk hi).2.2 (by omega) hf t
  have wk := S.weak _ _ _ _ adm
  set W : ℕ → ℝ × ℝ → ℝ := fun k z => work (M.C k) (strain (S.u1' z) (S.u2' z))
    (wε w1 w2 k z)
  set fb : ℕ → ℝ × ℝ → ℝ := fun k z => ev (M.bx k) z * ev (w1 k) z + ev (M.by_ k) z * ev (w2 k) z
  have iE : ∀ k < M.n, IntegrableOn (fun z => work (M.C k) (S.ε k z) (wε w1 w2 k z)) (M.T k) := by
    intro k hk
    unfold work
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hi : (fun z => wε w1 w2 k z i) = fun z => ev (Mesh.epsW w1 w2 k i) z := by
      funext z
      simp only [wε, strain, Mesh.epsW, HyperTri.Mesh.dP_10, HyperTri.Mesh.dP_01]
      split_ifs <;> simp [ev_add]
    have := ((M.int_mul (S.ε_int hk j).1 (Mesh.epsW w1 w2 k i)).const_mul (M.C k i j : ℝ))
    refine IntegrableOn.congr_fun this (fun z _ => ?_) (M.T_meas k)
    rw [show wε w1 w2 k z i = ev (Mesh.epsW w1 w2 k i) z from congrFun hi z]
    ring
  have ifb : ∀ k, IntegrableOn (fb k) (M.T k) := fun k =>
    M.int_cont (((continuous_ev _).mul (continuous_ev _)).add
      ((continuous_ev _).mul (continuous_ev _))).continuousOn
  have iW : ∀ k < M.n, IntegrableOn (W k) (M.T k) := fun k hk => by
    refine (((iE k hk).add (ifb k)).sub (M.int_poly k (M.resPoly w1 w2 k))).congr_fun
      (fun z _ => ?_) (M.T_meas k)
    have := S.work_split (w1 := w1) (w2 := w2) k z
    simp only [Pi.add_apply, Pi.sub_apply, W, fb]
    linarith
  have per : ∀ k < M.n, ∫ z in M.T k, work (M.C k) (S.ε k z) (wε w1 w2 k z) =
      (∫ z in M.T k, W k z) - (∫ z in M.T k, fb k z) +
        (intTri (M.resPoly w1 w2 k) (M.p k 0) (M.p k 1) (M.p k 2) : ℝ) := by
    intro k hk
    have hr : ∫ z in M.T k, ev (M.resPoly w1 w2 k) z =
        (intTri (M.resPoly w1 w2 k) (M.p k 0) (M.p k 1) (M.p k 2) : ℝ) :=
      integral_tri _ (M.facts h hk).J_pos
    have a1 : IntegrableOn (fun z => W k z - fb k z) (M.T k) := (iW k hk).sub (ifb k)
    rw [← hr, ← integral_sub (iW k hk) (ifb k), ← integral_add a1 (M.int_poly k _)]
    refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
    have := S.work_split (w1 := w1) (w2 := w2) k z
    simp only [W, fb]
    linarith
  rw [Finset.sum_congr rfl fun k hk => per k (Finset.mem_range.1 hk), Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have z1 : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, W k z =
      (∑ k ∈ Finset.range M.n, ∫ z in M.T k, fb k z) +
        ∑ k ∈ Finset.range M.n, ∑ i ∈ Finset.range 3,
          M.bd k i (fun z => ev (w1 k) z) (fun z => ev (w2 k) z) := wk
  rw [z1, Mesh.lowerRes, Rat.cast_sum]
  simp only [Mesh.bd_eq, Mesh.resTri, intTriZ_eq, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add,
    Rat.cast_add]
  simp only [Finset.sum_add_distrib]
  ring

/-- For every `λ > 0`, `|r| ≤ (λ E + N / λ) / 2`. -/
lemma abs_res_le (h : M.ok = true) (hw : M.testOk w1 w2 = true) {lam : ℝ} (hl : 0 < lam) :
    |((M.lowerRes w1 w2 : ℚ) : ℝ)| ≤ (lam * S.energy + (M.lowerNorm w1 w2 : ℝ) / lam) / 2 := by
  rw [← S.cross_eq h hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Sol.energy, lowerNorm_eq h, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have iN : IntegrableOn (fun z => work (M.C k) (wε w1 w2 k z) (wε w1 w2 k z)) (M.T k) :=
    IntegrableOn.congr_fun (M.int_poly k (M.normPoly w1 w2 k)) (fun z _ => ev_normPoly k z)
      (M.T_meas k)
  have iB : IntegrableOn (fun z => work (M.C k) (S.ε k z) (wε w1 w2 k z)) (M.T k) := by
    unfold work
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hi : ∀ z, wε w1 w2 k z i = ev (Mesh.epsW w1 w2 k i) z := by
      intro z
      simp only [wε, strain, Mesh.epsW, HyperTri.Mesh.dP_10, HyperTri.Mesh.dP_01]
      split_ifs <;> simp [ev_add]
    have := ((M.int_mul (S.ε_int hk j).1 (Mesh.epsW w1 w2 k i)).const_mul (M.C k i j : ℝ))
    refine IntegrableOn.congr_fun this (fun z _ => ?_) (M.T_meas k)
    rw [hi z]
    ring
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul, ← integral_div, ← integral_add, ← integral_div]
  · refine setIntegral_mono_on iB.abs ?_ (M.T_meas k) fun z _ => ?_
    · exact (((S.int_work hk).const_mul lam).add (iN.div_const lam)).div_const 2
    · exact (M.work_cross h hk (S.ε k z) (wε w1 w2 k z) hl).2
  · exact (S.int_work hk).const_mul lam
  · exact iN.div_const lam

/-- **`r² ≤ E · N`**: the residual tested with `w` is at most the product of the energies of the
error and of `w` (Cauchy–Schwarz). -/
theorem res_sq_le (h : M.ok = true) (hw : M.testOk w1 w2 = true) :
    ((M.lowerRes w1 w2 : ℚ) : ℝ) ^ 2 ≤ S.energy * (M.lowerNorm w1 w2 : ℝ) := by
  set R : ℝ := (M.lowerRes w1 w2 : ℝ)
  set N : ℝ := (M.lowerNorm w1 w2 : ℝ)
  have hE := S.energy_nonneg h
  have hN : 0 ≤ N := lowerNorm_nonneg h
  have hb : ∀ lam : ℝ, 0 < lam → |R| ≤ (lam * S.energy + N / lam) / 2 :=
    fun lam hl => S.abs_res_le h hw hl
  by_cases hR : R = 0
  · rw [hR]; simpa using mul_nonneg hE hN
  have hA : 0 < |R| := abs_pos.2 hR
  rcases hN.eq_or_lt with hN0 | hNp
  · exfalso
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

/-- **The energy of the error is at least `lo²`**: if `w` is a test displacement, `0 < r` and
`lo² N ≤ r²`, then `lo² ≤ Σ ∫ ε(u − u_h) · C ε(u − u_h)` for every true displacement `u`. -/
theorem lower_le (h : M.ok = true) (hw : M.testOk w1 w2 = true) {lo : ℚ}
    (hr : 0 < M.lowerRes w1 w2) (hc : lo ^ 2 * M.lowerNorm w1 w2 ≤ M.lowerRes w1 w2 ^ 2) :
    (lo : ℝ) ^ 2 ≤ S.energy := by
  have hs := S.res_sq_le h hw
  have hr' : (0 : ℝ) < M.lowerRes w1 w2 := by exact_mod_cast hr
  have hc' : (lo : ℝ) ^ 2 * M.lowerNorm w1 w2 ≤ (M.lowerRes w1 w2 : ℝ) ^ 2 := by
    exact_mod_cast hc
  have hN : (0 : ℝ) ≤ M.lowerNorm w1 w2 := lowerNorm_nonneg h
  have hNp : (0 : ℝ) < M.lowerNorm w1 w2 := by
    rcases hN.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hs; nlinarith
    · exact h0
  exact le_of_mul_le_mul_right (hc'.trans hs) hNp

end Sol

end ElasTri

end Englib
