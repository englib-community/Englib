/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TriCollapse.Defs
public import Englib.Core.FiniteElement.Tri

/-!
# Collapse loads of plane bodies on triangle meshes (limit analysis with finite elements)

The model: a body in plane strain made of a rigid, perfectly plastic material whose yield
condition on each triangle is `√((σxx − σyy)² + 4 σxy²) ≤ 2 c` (Tresca with shear strength `c`,
or von Mises in plane strain with `c = σ_y / √3`), with the associated flow rule and small
displacements. It carries forces on its sides and per area, some multiplied by a load factor `λ`
and some always there (`TriCollapse.Mesh`). A side is free or loaded, fixed, or a roller.

A **stress field** at load factor `λ` (`Field`) is a stress in balance with the loads that
nowhere exceeds the strength. By the bound theorems of limit analysis (`LimitAnalysis` for bars
and beams), a ductile body carries the load factor `λ` when such a field exists.

* **Lower bound** (`Mesh.nonempty_field`): stresses linear on each triangle that pass the exact
  checks of `Mesh.stressOk` are such a field, at every point of the body and not only at the
  corners.
* **Upper bound** (`Field.le_of_upperOk`): a velocity linear on each triangle, free to slip
  along the sides, that passes `Mesh.upperOk` shows that no stress field exists above a load
  factor: its plastic work is less than the work the loads would put in.

Together they bracket the collapse load factor. The checks use fractions only: the yield condition
is a comparison of squares, slip work needs no square root, and the square root in the work inside
a triangle is rounded up and checked.

What the upper bound covers: stress fields that are continuous up to the sides of each triangle
of the mesh, with integrable derivatives inside; they may jump across the sides. A field with a
fan of stresses at a point (a discontinuity at a corner) or a jump inside a triangle is not
covered by this theorem.

What is not checked here: that the triangles do not overlap (the checker proves it with
`Englib.Core.FiniteElement.TriCover`); that the material is ductile enough; large displacements,
buckling, fracture and non-associated flow (as in many soils). This says nothing about the safety
of a real structure.

## Main definitions

* `TriCollapse.Mesh`: the data; `Mesh.stressOk`, `Mesh.upperOk`: the exact checks.
* `TriCollapse.Field`: a stress field in balance with the loads, within the strength.

## Main statements

* `TriCollapse.Mesh.nonempty_field`: checked stresses are a stress field.
* `TriCollapse.Field.le_of_upperOk`: **no stress field exists above the load factor of a checked
  mechanism**.

## Summary

- Contents: collapse loads of plane bodies on triangle meshes
- Results: **a checked stress field and a checked mechanism bracket the collapse load factor**
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap

namespace Englib

open Poly2 DivTri PolyTri

namespace TriCollapse

open HyperTri (nx)

/-- The value at `z` of the linear function `a.1 + a.2.1 x + a.2.2 y`. -/
noncomputable def lin3 (a : ℚ × ℚ × ℚ) (z : ℝ × ℝ) : ℝ :=
  a.1 + a.2.1 * z.1 + a.2.2 * z.2

/-- The derivative of `lin3 a`. -/
noncomputable def lin3' (a : ℚ × ℚ × ℚ) : ℝ × ℝ →L[ℝ] ℝ :=
  (a.2.1 : ℝ) • fst ℝ ℝ ℝ + (a.2.2 : ℝ) • snd ℝ ℝ ℝ

lemma hasFDerivAt_lin3 (a : ℚ × ℚ × ℚ) (z : ℝ × ℝ) : HasFDerivAt (lin3 a) (lin3' a) z := by
  have h := ((hasFDerivAt_const (a.1 : ℝ) z).add
    (((fst ℝ ℝ ℝ).hasFDerivAt (x := z)).const_mul (a.2.1 : ℝ))).add
    (((snd ℝ ℝ ℝ).hasFDerivAt (x := z)).const_mul (a.2.2 : ℝ))
  rw [zero_add] at h
  exact h

lemma continuous_lin3 (a : ℚ × ℚ × ℚ) : Continuous (lin3 a) := by
  unfold lin3; fun_prop

lemma lin3'_10 (a : ℚ × ℚ × ℚ) : lin3' a (1, 0) = a.2.1 := by simp [lin3']

lemma lin3'_01 (a : ℚ × ℚ × ℚ) : lin3' a (0, 1) = a.2.2 := by simp [lin3']

/-- The force that the stress `(sxx, syy, sxy)` puts through a side given by the vector `d`, per
unit of the side's parameter: the stress times the outward normal of length `|d|`. -/
def forceR (d : ℝ × ℝ) (sxx syy sxy : ℝ) : ℝ × ℝ :=
  (sxx * d.2 - sxy * d.1, sxy * d.2 - syy * d.1)

/-- **Within the strength, the shear force on a side is at most `c |d|²`.** -/
lemma shear_le {c sxx syy sxy : ℝ} (hc : 0 ≤ c) (hy : (sxx - syy) ^ 2 + 4 * sxy ^ 2 ≤ 4 * c ^ 2)
    (d1 d2 : ℝ) :
    |(forceR (d1, d2) sxx syy sxy).1 * d1 + (forceR (d1, d2) sxx syy sxy).2 * d2| ≤
      c * (d1 ^ 2 + d2 ^ 2) := by
  have e : (forceR (d1, d2) sxx syy sxy).1 * d1 + (forceR (d1, d2) sxx syy sxy).2 * d2 =
      (sxx - syy) * (d1 * d2) + sxy * (d2 ^ 2 - d1 ^ 2) := by simp only [forceR]; ring
  rw [e]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have cs : ((sxx - syy) * (d1 * d2) + sxy * (d2 ^ 2 - d1 ^ 2)) ^ 2 ≤
      ((sxx - syy) ^ 2 + 4 * sxy ^ 2) * ((d1 * d2) ^ 2 + (d2 ^ 2 - d1 ^ 2) ^ 2 / 4) := by
    nlinarith [sq_nonneg ((sxx - syy) * (d2 ^ 2 - d1 ^ 2) / 2 - 2 * sxy * (d1 * d2))]
  have e2 : (d1 * d2) ^ 2 + (d2 ^ 2 - d1 ^ 2) ^ 2 / 4 = (d1 ^ 2 + d2 ^ 2) ^ 2 / 4 := by ring
  rw [e2] at cs
  have := mul_le_mul_of_nonneg_right hy
    (show (0 : ℝ) ≤ (d1 ^ 2 + d2 ^ 2) ^ 2 / 4 by positivity)
  nlinarith

/-- **Within the strength, the work of a stress on a flow that keeps the volume is at most
`c √((ex − ey)² + g²)`.** -/
lemma work_le {c sxx syy sxy ex ey g R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hy : (sxx - syy) ^ 2 + 4 * sxy ^ 2 ≤ 4 * c ^ 2) (hdiv : ex + ey = 0)
    (hR2 : (ex - ey) ^ 2 + g ^ 2 ≤ R ^ 2) :
    sxx * ex + sxy * g + syy * ey ≤ c * R := by
  have e : sxx * ex + sxy * g + syy * ey = (sxx - syy) / 2 * (ex - ey) + sxy * g := by
    rw [show ey = -ex by linarith]; ring
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  have cs : ((sxx - syy) / 2 * (ex - ey) + sxy * g) ^ 2 ≤
      (((sxx - syy) ^ 2 + 4 * sxy ^ 2) / 4) * ((ex - ey) ^ 2 + g ^ 2) := by
    nlinarith [sq_nonneg ((sxx - syy) / 2 * g - sxy * (ex - ey))]
  have := mul_le_mul (show ((sxx - syy) ^ 2 + 4 * sxy ^ 2) / 4 ≤ c ^ 2 by linarith) hR2
    (by positivity) (sq_nonneg c)
  nlinarith

/-- A stress field on the mesh at load factor `lam`: in balance with the loads, within the
strength everywhere, continuous up to the sides of each triangle. -/
structure Field (M : Mesh) (lam : ℝ) where
  /-- The stress `σxx` on each triangle. -/
  xx : ℕ → ℝ × ℝ → ℝ
  /-- The stress `σyy`. -/
  yy : ℕ → ℝ × ℝ → ℝ
  /-- The stress `σxy`. -/
  xy : ℕ → ℝ × ℝ → ℝ
  /-- The derivative of `σxx`. -/
  xx' : ℕ → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ
  /-- The derivative of `σyy`. -/
  yy' : ℕ → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ
  /-- The derivative of `σxy`. -/
  xy' : ℕ → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ
  cont : ∀ k < M.base.n, ContinuousOn (xx k) (M.base.T k) ∧ ContinuousOn (yy k) (M.base.T k) ∧
    ContinuousOn (xy k) (M.base.T k)
  diff : ∀ k < M.base.n, ∀ z ∈ M.base.TO k, HasFDerivAt (xx k) (xx' k z) z ∧
    HasFDerivAt (yy k) (yy' k z) z ∧ HasFDerivAt (xy k) (xy' k z) z
  integ : ∀ k < M.base.n, ∀ w ∈ [xx' k, yy' k, xy' k],
    IntegrableOn (fun z => w z (1, 0)) (M.base.T k) ∧
      IntegrableOn (fun z => w z (0, 1)) (M.base.T k)
  balx : ∀ k < M.base.n, ∀ z ∈ M.base.T k,
    xx' k z (1, 0) + xy' k z (0, 1) + lam * (M.body k).1 + (M.weight k).1 = 0
  baly : ∀ k < M.base.n, ∀ z ∈ M.base.T k,
    xy' k z (1, 0) + yy' k z (0, 1) + lam * (M.body k).2 + (M.weight k).2 = 0
  yield : ∀ k < M.base.n, ∀ z ∈ M.base.T k,
    (xx k z - yy k z) ^ 2 + 4 * xy k z ^ 2 ≤ 4 * (M.c k : ℝ) ^ 2
  shared : ∀ k < M.base.n, ∀ i < 3, M.base.kind k i = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
    forceR (pt (M.d k i)) (xx k (M.base.seg k i t)) (yy k (M.base.seg k i t))
        (xy k (M.base.seg k i t)) =
      forceR (pt (M.d k i)) (xx (M.base.nbr k i).1 (M.base.seg k i t))
        (yy (M.base.nbr k i).1 (M.base.seg k i t)) (xy (M.base.nbr k i).1 (M.base.seg k i t))
  loaded : ∀ k < M.base.n, ∀ i < 3, M.base.kind k i = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
    forceR (pt (M.d k i)) (xx k (M.base.seg k i t)) (yy k (M.base.seg k i t))
        (xy k (M.base.seg k i t)) =
      (lam * (M.live k i).1 + (M.dead k i).1, lam * (M.live k i).2 + (M.dead k i).2)
  roller : ∀ k < M.base.n, ∀ i < 3, M.base.kind k i = 3 → ∀ t ∈ Icc (0 : ℝ) 1,
    (forceR (pt (M.d k i)) (xx k (M.base.seg k i t)) (yy k (M.base.seg k i t))
          (xy k (M.base.seg k i t))).1 * (pt (M.d k i)).1 +
        (forceR (pt (M.d k i)) (xx k (M.base.seg k i t)) (yy k (M.base.seg k i t))
          (xy k (M.base.seg k i t))).2 * (pt (M.d k i)).2 =
      (lam * (M.live k i).1 + (M.dead k i).1) * (pt (M.d k i)).1 +
        (lam * (M.live k i).2 + (M.dead k i).2) * (pt (M.d k i)).2

namespace Mesh

variable (M : Mesh)

/-- The geometry of side `i` of triangle `k`, as `geoOk` checked it. -/
structure Geo (k i : ℕ) : Prop where
  kind_le : M.base.kind k i ≤ 3
  nbr_lt : M.base.kind k i = 0 → (M.base.nbr k i).1 < M.base.n ∧ (M.base.nbr k i).2 < 3
  nbr_nbr : M.base.kind k i = 0 →
    M.base.nbr (M.base.nbr k i).1 (M.base.nbr k i).2 = (k, i)
  nbr_kind : M.base.kind k i = 0 → M.base.kind (M.base.nbr k i).1 (M.base.nbr k i).2 = 0
  nbr_P : M.base.kind k i = 0 → M.p (M.base.nbr k i).1 (M.base.nbr k i).2 = M.p k (nx i)
  nbr_Q : M.base.kind k i = 0 → M.p (M.base.nbr k i).1 (nx (M.base.nbr k i).2) = M.p k i

lemma geo {k i : ℕ} (h : M.geoOk k i = true) : M.Geo k i := by
  unfold geoOk at h
  by_cases h0 : M.base.kind k i = 0
  · simp only [h0, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨by omega, fun _ => ⟨h1, h2⟩, fun _ => h3, fun _ => h4, fun _ => h5, fun _ => h6⟩
  · simp only [h0, ite_false, decide_eq_true_eq] at h
    exact ⟨h, fun a => absurd a h0, fun a => absurd a h0, fun a => absurd a h0,
      fun a => absurd a h0, fun a => absurd a h0⟩

lemma d_cast (k i : ℕ) : pt (M.d k i) = pt (M.p k (nx i)) - pt (M.p k i) := by
  ext <;> simp [d, pt]

lemma seg_eq (k i : ℕ) (t : ℝ) :
    M.base.seg k i t = pt (M.p k i) + t • (pt (M.p k (nx i)) - pt (M.p k i)) := rfl

/-- The linear function fitted to three corner values takes, at a point of the triangle, the
mean of those values with the point's weights. -/
lemma fit_phi {k : ℕ} (hJ : M.J k ≠ 0) (f : ℕ → ℚ) (s t : ℝ) :
    lin3 (M.fit k f) (phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (s, t)) =
      (1 - s - t) * f 0 + s * f 1 + t * f 2 := by
  have h : (M.J k : ℝ) ≠ 0 := by exact_mod_cast hJ
  have e : (M.J k : ℝ) = ((M.p k 1).1 - (M.p k 0).1) * ((M.p k 2).2 - (M.p k 0).2) -
      ((M.p k 2).1 - (M.p k 0).1) * ((M.p k 1).2 - (M.p k 0).2) := by
    simp only [J, HyperTri.Mesh.Jq]; push_cast; ring
  simp only [lin3, fit, phi_apply, pt]
  push_cast
  field_simp
  rw [e]
  ring

lemma fit_corner {k : ℕ} (hJ : M.J k ≠ 0) (f : ℕ → ℚ) {i : ℕ} (hi : i < 3) :
    lin3 (M.fit k f) (pt (M.p k i)) = f i := by
  have c0 : phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (0, 0) = pt (M.p k 0) := by
    rw [phi_apply]; ext <;> simp
  have c1 : phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (1, 0) = pt (M.p k 1) := by
    rw [phi_apply]; ext <;> simp
  have c2 : phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (0, 1) = pt (M.p k 2) := by
    rw [phi_apply]; ext <;> simp
  interval_cases i
  · rw [← c0, M.fit_phi hJ]; ring
  · rw [← c1, M.fit_phi hJ]; ring
  · rw [← c2, M.fit_phi hJ]; ring

/-- Along a side, the fitted function goes from one corner value to the other. -/
lemma fit_seg {k : ℕ} (hJ : M.J k ≠ 0) (f : ℕ → ℚ) {i : ℕ} (hi : i < 3) (t : ℝ) :
    lin3 (M.fit k f) (M.base.seg k i t) = (1 - t) * f i + t * f (nx i) := by
  have h1 := M.fit_corner hJ f hi
  have h2 := M.fit_corner hJ f (HyperTri.Mesh.nx_lt hi)
  rw [M.seg_eq, ← h1, ← h2]
  simp only [lin3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

/-- What `stressTriOk` checked on triangle `k`. -/
structure StressFacts (s : Stresses) (lam : ℚ) (k : ℕ) : Prop where
  J_pos : 0 < M.J k
  c_nonneg : 0 ≤ M.c k
  balx : (M.fit k fun i => (s k i).1).2.1 + (M.fit k fun i => (s k i).2.2).2.2 +
    lam * (M.body k).1 + (M.weight k).1 = 0
  baly : (M.fit k fun i => (s k i).2.2).2.1 + (M.fit k fun i => (s k i).2.1).2.2 +
    lam * (M.body k).2 + (M.weight k).2 = 0
  yield : ∀ i < 3, M.yieldOk s k i = true
  geo : ∀ i < 3, M.Geo k i
  side : ∀ i < 3, M.stressSideOk s lam k i = true

lemma stressFacts {s : Stresses} {lam : ℚ} (h : M.stressOk s lam = true) {k : ℕ}
    (hk : k < M.base.n) : M.StressFacts s lam k := by
  rw [stressOk, Par.all_eq, List.all_eq_true] at h
  have h := h k (List.mem_range.2 hk)
  simp only [stressTriOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h6 : ∀ i < 3, (M.yieldOk s k i = true ∧ M.geoOk k i = true) ∧
      M.stressSideOk s lam k i = true := fun i hi => h5 i (by
    interval_cases i <;> simp)
  exact ⟨h1, h2, h3, h4, fun i hi => (h6 i hi).1.1, fun i hi => M.geo (h6 i hi).1.2,
    fun i hi => (h6 i hi).2⟩

/-- The yield condition holds inside a triangle when it holds at its corners. -/
lemma yield_inside {s : Stresses} {lam : ℚ} {k : ℕ} (F : M.StressFacts s lam k) {z : ℝ × ℝ}
    (hz : z ∈ M.base.T k) :
    (lin3 (M.fit k fun i => (s k i).1) z - lin3 (M.fit k fun i => (s k i).2.1) z) ^ 2 +
        4 * lin3 (M.fit k fun i => (s k i).2.2) z ^ 2 ≤ 4 * (M.c k : ℝ) ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨hs, ht, hst⟩ := hq
  have hJ := F.J_pos.ne'
  change (lin3 _ (phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (q.1, q.2)) -
    lin3 _ (phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (q.1, q.2))) ^ 2 +
    4 * lin3 _ (phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (q.1, q.2)) ^ 2 ≤ _
  rw [M.fit_phi hJ, M.fit_phi hJ, M.fit_phi hJ]
  have corner : ∀ i < 3, ((s k i).1 - (s k i).2.1 : ℝ) ^ 2 + (2 * (s k i).2.2 : ℝ) ^ 2 ≤
      4 * (M.c k : ℝ) ^ 2 := by
    intro i hi
    have h := F.yield i hi
    simp only [yieldOk, decide_eq_true_eq] at h
    have h' : (((s k i).1 - (s k i).2.1) * ((s k i).1 - (s k i).2.1) +
        4 * ((s k i).2.2 * (s k i).2.2) : ℝ) ≤ 4 * ((M.c k : ℝ) * M.c k) := by
      exact_mod_cast h
    nlinarith
  have c0 := corner 0 (by omega)
  have c1 := corner 1 (by omega)
  have c2 := corner 2 (by omega)
  set w0 : ℝ := 1 - q.1 - q.2 with hw0
  have h0 : 0 ≤ w0 := by rw [hw0]; linarith
  have key : ∀ a b d : ℝ, (w0 * a + q.1 * b + q.2 * d) ^ 2 ≤
      w0 * a ^ 2 + q.1 * b ^ 2 + q.2 * d ^ 2 := by
    intro a b d
    have e : w0 * a ^ 2 + q.1 * b ^ 2 + q.2 * d ^ 2 - (w0 * a + q.1 * b + q.2 * d) ^ 2 =
        w0 * q.1 * (a - b) ^ 2 + w0 * q.2 * (a - d) ^ 2 + q.1 * q.2 * (b - d) ^ 2 := by
      rw [hw0]; ring
    have : 0 ≤ w0 * q.1 * (a - b) ^ 2 + w0 * q.2 * (a - d) ^ 2 + q.1 * q.2 * (b - d) ^ 2 := by
      have := mul_nonneg h0 hs
      have := mul_nonneg h0 ht
      have := mul_nonneg hs ht
      positivity
    linarith
  have k1 := key ((s k 0).1 - (s k 0).2.1) ((s k 1).1 - (s k 1).2.1)
    ((s k 2).1 - (s k 2).2.1)
  have k2 := key (2 * (s k 0).2.2) (2 * (s k 1).2.2) (2 * (s k 2).2.2)
  have m0 := mul_le_mul_of_nonneg_left c0 h0
  have m1 := mul_le_mul_of_nonneg_left c1 hs
  have m2 := mul_le_mul_of_nonneg_left c2 ht
  have sum : w0 * (4 * (M.c k : ℝ) ^ 2) + q.1 * (4 * (M.c k : ℝ) ^ 2) +
      q.2 * (4 * (M.c k : ℝ) ^ 2) = 4 * (M.c k : ℝ) ^ 2 := by rw [hw0]; ring
  nlinarith

/-- The force through side `i` of a stress that is linear on triangle `k'`, at a point of the
side, from the forces at the side's two ends. -/
lemma force_seg {s : Stresses} {k k' i a b : ℕ} (hJ : M.J k' ≠ 0) (ha : a < 3) (hb : b < 3)
    {t : ℝ} {z : ℝ × ℝ} (hz : z = (1 - t) • pt (M.p k' a) + t • pt (M.p k' b)) :
    forceR (pt (M.d k i)) (lin3 (M.fit k' fun i => (s k' i).1) z)
        (lin3 (M.fit k' fun i => (s k' i).2.1) z) (lin3 (M.fit k' fun i => (s k' i).2.2) z) =
      (1 - t) • pt (M.force k i (s k' a)) + t • pt (M.force k i (s k' b)) := by
  have v : ∀ f : ℕ → ℚ, lin3 (M.fit k' f) z = (1 - t) * f a + t * f b := by
    intro f
    rw [← M.fit_corner hJ f ha, ← M.fit_corner hJ f hb, hz]
    simp only [lin3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [v, v, v]
  ext <;> simp [forceR, force, pt] <;> ring

/-- **Stresses that pass the checks are a stress field**: the load factor `lam` is a lower bound
of the collapse load factor. -/
theorem nonempty_field {s : Stresses} {lam : ℚ} (h : M.stressOk s lam = true) :
    Nonempty (Field M lam) := by
  have F : ∀ k < M.base.n, M.StressFacts s lam k := fun k hk => M.stressFacts h hk
  have segc : ∀ k i : ℕ, ∀ t : ℝ, M.base.seg k i t =
      (1 - t) • pt (M.p k i) + t • pt (M.p k (nx i)) := by
    intro k i t; rw [M.seg_eq]; module
  refine ⟨{
    xx := fun k => lin3 (M.fit k fun i => (s k i).1)
    yy := fun k => lin3 (M.fit k fun i => (s k i).2.1)
    xy := fun k => lin3 (M.fit k fun i => (s k i).2.2)
    xx' := fun k _ => lin3' (M.fit k fun i => (s k i).1)
    yy' := fun k _ => lin3' (M.fit k fun i => (s k i).2.1)
    xy' := fun k _ => lin3' (M.fit k fun i => (s k i).2.2)
    cont := fun _ _ => ⟨(continuous_lin3 _).continuousOn, (continuous_lin3 _).continuousOn,
      (continuous_lin3 _).continuousOn⟩
    diff := fun _ _ z _ => ⟨hasFDerivAt_lin3 _ z, hasFDerivAt_lin3 _ z, hasFDerivAt_lin3 _ z⟩
    integ := fun k _ w hw => by
      have i : ∀ c : ℝ, IntegrableOn (fun _ : ℝ × ℝ => c) (M.base.T k) := fun c =>
        continuousOn_const.integrableOn_compact (M.base.T_compact k)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨i _, i _⟩
    balx := fun k hk _ _ => by
      simp only [lin3'_10, lin3'_01]; exact_mod_cast (F k hk).balx
    baly := fun k hk _ _ => by
      simp only [lin3'_10, lin3'_01]; exact_mod_cast (F k hk).baly
    yield := fun k hk _ hz => M.yield_inside (F k hk) hz
    shared := fun k hk i hi h0 t _ => by
      have G := (F k hk).geo i hi
      have Fk' := F _ (G.nbr_lt h0).1
      have hs := (F k hk).side i hi
      simp only [stressSideOk, h0, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [M.force_seg (s := s) (k := k) (k' := k) (i := i) (a := i) (b := nx i)
          (F k hk).J_pos.ne' hi (HyperTri.Mesh.nx_lt hi) (segc k i t),
        M.force_seg (s := s) (k := k) (k' := (M.base.nbr k i).1) (i := i)
          (a := nx (M.base.nbr k i).2) (b := (M.base.nbr k i).2) Fk'.J_pos.ne'
          (HyperTri.Mesh.nx_lt (G.nbr_lt h0).2) (G.nbr_lt h0).2
          (by rw [segc, G.nbr_Q h0, G.nbr_P h0]), hs.1, hs.2]
    loaded := fun k hk i hi h1 t _ => by
      have hs := (F k hk).side i hi
      simp only [stressSideOk, h1, one_ne_zero, ite_false, ite_true, Bool.and_eq_true,
        decide_eq_true_eq] at hs
      rw [M.force_seg (s := s) (k := k) (k' := k) (i := i) (a := i) (b := nx i)
        (F k hk).J_pos.ne' hi (HyperTri.Mesh.nx_lt hi) (segc k i t), hs.1, hs.2]
      ext <;> simp [load, pt] <;> ring
    roller := fun k hk i hi h3 t _ => by
      have hs := (F k hk).side i hi
      simp only [stressSideOk, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [M.force_seg (s := s) (k := k) (k' := k) (i := i) (a := i) (b := nx i)
        (F k hk).J_pos.ne' hi (HyperTri.Mesh.nx_lt hi) (segc k i t)]
      have e1 : ((dot (M.force k i (s k i)) (M.d k i) : ℚ) : ℝ) =
          (dot (M.load lam k i) (M.d k i) : ℚ) := by exact_mod_cast hs.1
      have e2 : ((dot (M.force k i (s k (nx i))) (M.d k i) : ℚ) : ℝ) =
          (dot (M.load lam k i) (M.d k i) : ℚ) := by exact_mod_cast hs.2
      simp only [dot, load] at e1 e2
      push_cast at e1 e2
      simp only [pt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (1 - t) * e1 + t * e2 }⟩


/-! ### The upper bound -/

/-- What `velTriOk` checked on triangle `k`. -/
structure VelFacts (v : Velocities) (k : ℕ) : Prop where
  J_pos : 0 < M.J k
  c_nonneg : 0 ≤ M.c k
  div : (M.fit k fun i => (v k i).1).2.1 + (M.fit k fun i => (v k i).2).2.2 = 0
  geo : ∀ i < 3, M.Geo k i
  side : ∀ i < 3, M.velSideOk v k i = true

lemma velFacts {v : Velocities} (h : M.velOk v = true) {k : ℕ} (hk : k < M.base.n) :
    M.VelFacts v k := by
  rw [velOk, Par.all_eq, List.all_eq_true] at h
  have h := h k (List.mem_range.2 hk)
  simp only [velTriOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h5 : ∀ i < 3, M.geoOk k i = true ∧ M.velSideOk v k i = true := fun i hi => h4 i (by
    interval_cases i <;> simp)
  exact ⟨h1, h2, h3, fun i hi => M.geo (h5 i hi).1, fun i hi => (h5 i hi).2⟩

/-- The sides of a triangle lie in it. -/
lemma seg_mem (k : ℕ) {i : ℕ} (hi : i < 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    M.base.seg k i t ∈ M.base.T k := by
  obtain ⟨h0, h1⟩ := ht
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      M.base.seg k i t =
        phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (a, b) → M.base.seg k i t ∈ M.base.T k :=
    fun a b ha hb hab e => by rw [e]; exact mem_image_of_mem _ ⟨ha, hb, hab⟩
  interval_cases i
  · refine key t 0 h0 le_rfl (by linarith) ?_
    rw [M.seg_eq, phi_apply]; ext <;> simp [nx, p] <;> ring
  · refine key (1 - t) t (by linarith) h0 (by linarith) ?_
    rw [M.seg_eq, phi_apply]; ext <;> simp [nx, p] <;> ring
  · refine key 0 (1 - t) le_rfl (by linarith) (by linarith) ?_
    rw [M.seg_eq, phi_apply]; ext <;> simp [nx, p] <;> ring

lemma d_sq_pos {k : ℕ} (hJ : 0 < M.J k) {i : ℕ} (hi : i < 3) :
    (0 : ℝ) < (M.d k i).1 ^ 2 + (M.d k i).2 ^ 2 := by
  have h : ¬((M.d k i).1 = 0 ∧ (M.d k i).2 = 0) := by
    rintro ⟨h1, h2⟩
    apply hJ.ne'
    simp only [d, sub_eq_zero] at h1 h2
    have e : M.p k (nx i) = M.p k i := Prod.ext h1 h2
    unfold J HyperTri.Mesh.Jq
    interval_cases i <;>
      simp only [nx, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false] at e <;>
      rw [e] <;> ring
  have : (0 : ℚ) < (M.d k i).1 ^ 2 + (M.d k i).2 ^ 2 := by
    rcases not_and_or.1 h with h | h
    · have := sq_nonneg (M.d k i).2
      have := pow_two_pos_of_ne_zero h
      linarith
    · have := sq_nonneg (M.d k i).1
      have := pow_two_pos_of_ne_zero h
      linarith
  exact_mod_cast this

/-- A velocity across a side of zero normal part does at most the work `c |J · d|` against a
force whose shear is at most `c |d|²`. -/
lemma tang_le {tr1 tr2 d1 d2 J1 J2 c : ℝ} (hd : 0 < d1 ^ 2 + d2 ^ 2)
    (hn : J1 * d2 - J2 * d1 = 0) (hs : |tr1 * d1 + tr2 * d2| ≤ c * (d1 ^ 2 + d2 ^ 2)) :
    |tr1 * J1 + tr2 * J2| ≤ c * |J1 * d1 + J2 * d2| := by
  have e : (tr1 * J1 + tr2 * J2) * (d1 ^ 2 + d2 ^ 2) =
      (tr1 * d1 + tr2 * d2) * (J1 * d1 + J2 * d2) := by
    linear_combination (tr1 * d2 - tr2 * d1) * hn
  have h := congrArg abs e
  rw [abs_mul, abs_mul, abs_of_pos hd] at h
  have h2 := mul_le_mul_of_nonneg_right hs (abs_nonneg (J1 * d1 + J2 * d2))
  nlinarith

lemma int_lerp (p q : ℝ) : ∫ t in (0 : ℝ)..1, ((1 - t) * p + t * q) = (p + q) / 2 := by
  have e : (fun t : ℝ => (1 - t) * p + t * q) = fun t => p + t * (q - p) := by ext t; ring
  rw [e, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [intervalIntegral.integral_mul_const]
  ring

lemma int_abs_le {f : ℝ → ℝ} {c a b : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ c * |(1 - t) * a + t * b|) :
    |∫ t in (0 : ℝ)..1, f t| ≤ c * (|a| + |b|) / 2 := by
  have e : c * (|a| + |b|) / 2 = ∫ t in (0 : ℝ)..1, ((1 - t) * (c * |a|) + t * (c * |b|)) := by
    rw [int_lerp]; ring
  rw [e, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs]
  refine (h t ht').trans ?_
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have := abs_add_le ((1 - t) * a) (t * b)
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg ht'.1] at this
  nlinarith [mul_le_mul_of_nonneg_left this hc]

lemma sqrtUpQ_spec (q : ℚ) : 0 ≤ sqrtUpQ q ∧ q ≤ sqrtUpQ q * sqrtUpQ q := by
  unfold sqrtUpQ
  simp only
  split_ifs with h
  · exact h
  · refine ⟨le_trans zero_le_one (le_max_left _ _), ?_⟩
    have h1 : (1 : ℚ) ≤ max 1 q := le_max_left _ _
    have h2 : q ≤ max 1 q := le_max_right _ _
    nlinarith

/-- The linear function fitted to a sum of corner values is the sum of the fitted ones. -/
lemma fit_add (k : ℕ) (α β : ℚ) (f g : ℕ → ℚ) (z : ℝ × ℝ) :
    lin3 (M.fit k fun i => α * f i + β * g i) z =
      α * lin3 (M.fit k f) z + β * lin3 (M.fit k g) z := by
  simp only [lin3, fit]; push_cast; ring

/-- The integral of a linear function over a triangle is the fraction `intLin`. -/
lemma integral_lin3 {k : ℕ} (hJ : 0 < M.J k) (a : ℚ × ℚ × ℚ) :
    ∫ z in M.base.T k, lin3 a z = M.intLin k a := by
  have hJ' : 0 < DivTri.J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) := by
    have : (0 : ℝ) < (M.J k : ℝ) := by exact_mod_cast hJ
    simp only [J, HyperTri.Mesh.Jq] at this
    push_cast at this
    simpa [DivTri.J, pt] using this
  have h := integral_tri [[a.1, a.2.2], [a.2.1]] hJ'
  rw [intLin, ← h]
  refine setIntegral_congr_fun (M.base.T_meas k) fun z _ => ?_
  simp [lin3, Poly2.ev, Poly.ev]
  ring

/-- The work per time of the forces `f` on side `i` of triangle `k`, if it is loaded or a
roller, with real numbers. -/
noncomputable def sideW (f : ℕ → ℕ → ℚ × ℚ) (v : Velocities) (k i : ℕ) : ℝ :=
  (M.sideWork f v k i : ℚ)

end Mesh

namespace Field

open Mesh

variable {M : Mesh} {lam : ℝ} (S : Field M lam) (v : Velocities)

/-- The velocity along `x`, on triangle `k`. -/
noncomputable def vx (k : ℕ) (z : ℝ × ℝ) : ℝ := lin3 (M.fit k fun i => (v k i).1) z

/-- The velocity along `y`. -/
noncomputable def vy (k : ℕ) (z : ℝ × ℝ) : ℝ := lin3 (M.fit k fun i => (v k i).2) z

/-- The force of the stress on side `i` of triangle `k`, at `t` along the side. -/
noncomputable def tr (k i : ℕ) (t : ℝ) : ℝ × ℝ :=
  forceR (pt (M.d k i)) (S.xx k (M.base.seg k i t)) (S.yy k (M.base.seg k i t))
    (S.xy k (M.base.seg k i t))

/-- The power of the stress of triangle `k` through its side `i`. -/
noncomputable def Sd (k i : ℕ) : ℝ :=
  side (fun z => S.xx k z * vx (M := M) v k z + S.xy k z * vy (M := M) v k z)
    (fun z => S.xy k z * vx (M := M) v k z + S.yy k z * vy (M := M) v k z)
    (pt (M.p k i)) (pt (M.p k (nx i)))

lemma Sd_eq (k i : ℕ) : S.Sd v k i = ∫ t in (0 : ℝ)..1,
    ((S.tr k i t).1 * vx (M := M) v k (M.base.seg k i t) +
      (S.tr k i t).2 * vy (M := M) v k (M.base.seg k i t)) := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : pt (M.p k i) + t • (pt (M.p k (nx i)) - pt (M.p k i)) = M.base.seg k i t := rfl
  have d1 : (pt (M.d k i)).1 = (pt (M.p k (nx i))).1 - (pt (M.p k i)).1 := by
    rw [M.d_cast]; rfl
  have d2 : (pt (M.d k i)).2 = (pt (M.p k (nx i))).2 - (pt (M.p k i)).2 := by
    rw [M.d_cast]; rfl
  simp only [e, tr, forceR, d1, d2]
  ring

lemma cont_tr {k i : ℕ} (hk : k < M.base.n) (hi : i < 3) :
    ContinuousOn (fun t => (S.tr k i t).1) (Icc 0 1) ∧
      ContinuousOn (fun t => (S.tr k i t).2) (Icc 0 1) := by
  have hs : Continuous (M.base.seg k i) := by
    unfold HyperTri.Mesh.seg; fun_prop
  have m : MapsTo (M.base.seg k i) (Icc 0 1) (M.base.T k) := fun t ht => M.seg_mem k hi ht
  obtain ⟨c1, c2, c3⟩ := S.cont k hk
  have a := c1.comp hs.continuousOn m
  have b := c2.comp hs.continuousOn m
  have c := c3.comp hs.continuousOn m
  exact ⟨(a.mul continuousOn_const).sub (c.mul continuousOn_const),
    (c.mul continuousOn_const).sub (b.mul continuousOn_const)⟩

/-- The velocity of triangle `k` along its side `i`, from one corner value to the other. -/
lemma v_seg {k i : ℕ} (hJ : M.J k ≠ 0) (hi : i < 3) (t : ℝ) :
    vx (M := M) v k (M.base.seg k i t) = (1 - t) * (v k i).1 + t * (v k (nx i)).1 ∧
      vy (M := M) v k (M.base.seg k i t) = (1 - t) * (v k i).2 + t * (v k (nx i)).2 :=
  ⟨M.fit_seg hJ _ hi t, M.fit_seg hJ _ hi t⟩

/-- The integrand of `Sd` can be integrated. -/
lemma int_side {k i : ℕ} (hk : k < M.base.n) (hi : i < 3) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    IntervalIntegrable (fun t => (S.tr k i t).1 * f t + (S.tr k i t).2 * g t) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  obtain ⟨a, b⟩ := S.cont_tr hk hi
  exact (a.mul hf.continuousOn).add (b.mul hg.continuousOn)

/-- On a loaded side, and on a roller, the stress puts in the work of the load. -/
lemma Sd_load (h : M.velOk v = true) {k i : ℕ} (hk : k < M.base.n) (hi : i < 3)
    (h13 : M.base.kind k i = 1 ∨ M.base.kind k i = 3) :
    S.Sd v k i = lam * M.sideW M.live v k i + M.sideW M.dead v k i := by
  have F := M.velFacts h hk
  set L1 : ℝ := lam * (M.live k i).1 + (M.dead k i).1 with hL1
  set L2 : ℝ := lam * (M.live k i).2 + (M.dead k i).2 with hL2
  have goal : S.Sd v k i = ∫ t in (0 : ℝ)..1, ((1 - t) * (L1 * (v k i).1 + L2 * (v k i).2) +
      t * (L1 * (v k (nx i)).1 + L2 * (v k (nx i)).2)) := by
    rw [S.Sd_eq]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨ex, ey⟩ := v_seg (M := M) v F.J_pos.ne' hi t
    rcases h13 with h1 | h3
    · have e : S.tr k i t = (L1, L2) := S.loaded k hk i hi h1 t ht
      simp only [e, ex, ey]; ring
    · have e : (S.tr k i t).1 * (pt (M.d k i)).1 + (S.tr k i t).2 * (pt (M.d k i)).2 =
          L1 * (pt (M.d k i)).1 + L2 * (pt (M.d k i)).2 := S.roller k hk i hi h3 t ht
      have hs := F.side i hi
      simp only [velSideOk, h3, show (3 : ℕ) ≠ 0 by decide, ite_false, or_true, ite_true,
        Bool.and_eq_true, across] at hs
      have n1 : ((v k i).1 : ℝ) * (M.d k i).2 - (v k i).2 * (M.d k i).1 = 0 := by
        exact_mod_cast of_decide_eq_true hs.1
      have n2 : ((v k (nx i)).1 : ℝ) * (M.d k i).2 - (v k (nx i)).2 * (M.d k i).1 = 0 := by
        exact_mod_cast of_decide_eq_true hs.2
      have pos := M.d_sq_pos F.J_pos hi
      simp only [pt] at e
      simp only [ex, ey]
      set V1 : ℝ := (1 - t) * (v k i).1 + t * (v k (nx i)).1 with hV1
      set V2 : ℝ := (1 - t) * (v k i).2 + t * (v k (nx i)).2 with hV2
      have n : V1 * (M.d k i).2 - V2 * (M.d k i).1 = 0 := by
        rw [hV1, hV2]; linear_combination (1 - t) * n1 + t * n2
      have key : ((S.tr k i t).1 * V1 + (S.tr k i t).2 * V2 - (L1 * V1 + L2 * V2)) *
          (((M.d k i).1 : ℝ) ^ 2 + ((M.d k i).2 : ℝ) ^ 2) = 0 := by
        linear_combination (V1 * (M.d k i).1 + V2 * (M.d k i).2) * e +
          (((S.tr k i t).1 - L1) * (M.d k i).2 - ((S.tr k i t).2 - L2) * (M.d k i).1) * n
      have z := (mul_eq_zero.1 key).resolve_right pos.ne'
      have e2 : (1 - t) * (L1 * (v k i).1 + L2 * (v k i).2) +
          t * (L1 * (v k (nx i)).1 + L2 * (v k (nx i)).2) = L1 * V1 + L2 * V2 := by
        rw [hV1, hV2]; ring
      rw [e2]
      exact sub_eq_zero.1 z
  rw [goal, int_lerp, Mesh.sideW, Mesh.sideW]
  simp only [sideWork, ite_eq_left h13, dot, hL1, hL2]
  push_cast
  ring

/-- On a fixed side, the power through the side is at most the work of slipping along it. -/
lemma Sd_fixed (h : M.velOk v = true) {k i : ℕ} (hk : k < M.base.n) (hi : i < 3)
    (h2 : M.base.kind k i = 2) : |S.Sd v k i| ≤ (M.slip v k i : ℚ) := by
  have F := M.velFacts h hk
  have hs := F.side i hi
  simp only [velSideOk, h2, show (2 : ℕ) ≠ 0 by decide, ite_false, true_or, ite_true,
    Bool.and_eq_true, across] at hs
  have n1 : ((v k i).1 : ℝ) * (M.d k i).2 - (v k i).2 * (M.d k i).1 = 0 := by
    exact_mod_cast of_decide_eq_true hs.1
  have n2 : ((v k (nx i)).1 : ℝ) * (M.d k i).2 - (v k (nx i)).2 * (M.d k i).1 = 0 := by
    exact_mod_cast of_decide_eq_true hs.2
  have hc : (0 : ℝ) ≤ M.c k := by exact_mod_cast F.c_nonneg
  rw [S.Sd_eq]
  have e : ((M.slip v k i : ℚ) : ℝ) = M.c k *
      (|((v k i).1 : ℝ) * (M.d k i).1 + (v k i).2 * (M.d k i).2| +
        |((v k (nx i)).1 : ℝ) * (M.d k i).1 + (v k (nx i)).2 * (M.d k i).2|) / 2 := by
    simp only [slip, h2, show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true, absQ, dot, ← abs.eq_1]
    push_cast
    ring
  rw [e]
  refine int_abs_le hc fun t ht => ?_
  obtain ⟨ex, ey⟩ := v_seg (M := M) v F.J_pos.ne' hi t
  rw [ex, ey]
  have pos := M.d_sq_pos F.J_pos hi
  have sh : |(S.tr k i t).1 * (M.d k i).1 + (S.tr k i t).2 * (M.d k i).2| ≤
      M.c k * (((M.d k i).1 : ℝ) ^ 2 + ((M.d k i).2 : ℝ) ^ 2) :=
    shear_le hc (S.yield k hk _ (M.seg_mem k hi ht)) _ _
  refine (tang_le pos (by linear_combination (1 - t) * n1 + t * n2) sh).trans_eq ?_
  congr 2
  ring

/-- On a shared side, the powers of the two triangles add up to at most the work of slipping
between them. -/
lemma Sd_shared (h : M.velOk v = true) {k i : ℕ} (hk : k < M.base.n) (hi : i < 3)
    (h0 : M.base.kind k i = 0) :
    |S.Sd v k i + S.Sd v (M.base.nbr k i).1 (M.base.nbr k i).2| ≤
      (M.slip v k i : ℚ) + (M.slip v (M.base.nbr k i).1 (M.base.nbr k i).2 : ℚ) := by
  have F := M.velFacts h hk
  have G := F.geo i hi
  set k' := (M.base.nbr k i).1 with hk'
  set i' := (M.base.nbr k i).2 with hi'
  have hkn : k' < M.base.n := (G.nbr_lt h0).1
  have hin : i' < 3 := (G.nbr_lt h0).2
  have F' := M.velFacts h hkn
  have rev : ∀ t : ℝ, M.base.seg k' i' (1 - t) = M.base.seg k i t := by
    intro t
    rw [M.seg_eq, M.seg_eq, G.nbr_Q h0, G.nbr_P h0]; module
  have eback : S.Sd v k' i' = -∫ t in (0 : ℝ)..1,
      ((S.tr k i t).1 * vx (M := M) v k' (M.base.seg k i t) +
        (S.tr k i t).2 * vy (M := M) v k' (M.base.seg k i t)) := by
    rw [Sd, G.nbr_Q h0, G.nbr_P h0, HyperTri.Mesh.side_rev, neg_inj]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have e : pt (M.p k i) + t • (pt (M.p k (nx i)) - pt (M.p k i)) = M.base.seg k i t := rfl
    have tr : S.tr k i t = forceR (pt (M.d k i)) (S.xx k' (M.base.seg k i t))
        (S.yy k' (M.base.seg k i t)) (S.xy k' (M.base.seg k i t)) := S.shared k hk i hi h0 t ht
    have d1 : (pt (M.d k i)).1 = (pt (M.p k (nx i))).1 - (pt (M.p k i)).1 := by
      rw [M.d_cast]; rfl
    have d2 : (pt (M.d k i)).2 = (pt (M.p k (nx i))).2 - (pt (M.p k i)).2 := by
      rw [M.d_cast]; rfl
    simp only [e, tr, forceR, d1, d2]
    ring
  have vxc : ∀ j : ℕ, Continuous fun t => vx (M := M) v j (M.base.seg k i t) := fun j =>
    (continuous_lin3 _).comp (by unfold HyperTri.Mesh.seg; fun_prop)
  have vyc : ∀ j : ℕ, Continuous fun t => vy (M := M) v j (M.base.seg k i t) := fun j =>
    (continuous_lin3 _).comp (by unfold HyperTri.Mesh.seg; fun_prop)
  rw [eback, S.Sd_eq, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
    (S.int_side hk hi (vxc k) (vyc k)) (S.int_side hk hi (vxc k') (vyc k'))]
  -- the jump of the velocity across the side
  have hs := F.side i hi
  simp only [velSideOk, h0, ite_true, Bool.and_eq_true, decide_eq_true_eq, across,
    ← hk', ← hi'] at hs
  have n1 : ((v k i).1 : ℝ) * (M.d k i).2 - (v k i).2 * (M.d k i).1 =
      (v k' (nx i')).1 * (M.d k i).2 - (v k' (nx i')).2 * (M.d k i).1 := by exact_mod_cast hs.1
  have n2 : ((v k (nx i)).1 : ℝ) * (M.d k i).2 - (v k (nx i)).2 * (M.d k i).1 =
      (v k' i').1 * (M.d k i).2 - (v k' i').2 * (M.d k i).1 := by exact_mod_cast hs.2
  set a : ℝ := ((v k i).1 - (v k' (nx i')).1) * (M.d k i).1 +
    ((v k i).2 - (v k' (nx i')).2) * (M.d k i).2 with ha
  set b : ℝ := ((v k (nx i)).1 - (v k' i').1) * (M.d k i).1 +
    ((v k (nx i)).2 - (v k' i').2) * (M.d k i).2 with hb
  set c : ℝ := min (M.c k : ℝ) (M.c k') with hc
  have c0 : 0 ≤ c := le_min (by exact_mod_cast F.c_nonneg) (by exact_mod_cast F'.c_nonneg)
  -- the two shares of the work of slipping
  have back : M.d k' i' = (-(M.d k i).1, -(M.d k i).2) := by
    have q : M.p k' (nx i') = M.p k i := G.nbr_Q h0
    have r : M.p k' i' = M.p k (nx i) := G.nbr_P h0
    unfold d
    rw [q, r, neg_sub, neg_sub]
  have kk : M.base.kind k' i' = 0 := G.nbr_kind h0
  have nn : M.base.nbr k' i' = (k, i) := G.nbr_nbr h0
  have s1 : ((M.slip v k i : ℚ) : ℝ) = c * (|a| + |b|) / 4 := by
    simp only [slip, h0, ite_true, absQ, dot, ← hk', ← hi', ← abs.eq_1]
    simp only [ha, hb, hc, sub_mul]
    push_cast
    congr 2
    ring_nf
  have s2 : ((M.slip v k' i' : ℚ) : ℝ) = c * (|a| + |b|) / 4 := by
    have e1 : dot (v k' i') (M.d k' i') - dot (v k (nx i)) (M.d k' i') =
        (v k (nx i)).1 * (M.d k i).1 + (v k (nx i)).2 * (M.d k i).2 -
          ((v k' i').1 * (M.d k i).1 + (v k' i').2 * (M.d k i).2) := by
      rw [back]; simp only [dot]; ring
    have e2 : dot (v k' (nx i')) (M.d k' i') - dot (v k i) (M.d k' i') =
        (v k i).1 * (M.d k i).1 + (v k i).2 * (M.d k i).2 -
          ((v k' (nx i')).1 * (M.d k i).1 + (v k' (nx i')).2 * (M.d k i).2) := by
      rw [back]; simp only [dot]; ring
    simp only [slip, kk, ite_true, nn, absQ, ← abs.eq_1, e1, e2]
    simp only [ha, hb, hc, sub_mul, min_comm (M.c k : ℝ)]
    push_cast
    rw [add_comm]
    congr 3 <;> ring_nf
  rw [s1, s2, show c * (|a| + |b|) / 4 + c * (|a| + |b|) / 4 = c * (|a| + |b|) / 2 by ring]
  refine int_abs_le c0 fun t ht => ?_
  obtain ⟨ex, ey⟩ := v_seg (M := M) v F.J_pos.ne' hi t
  have ex' := (v_seg (M := M) v F'.J_pos.ne' hin (1 - t)).1
  have ey' := (v_seg (M := M) v F'.J_pos.ne' hin (1 - t)).2
  rw [rev] at ex' ey'
  set J1 : ℝ := (1 - t) * ((v k i).1 - (v k' (nx i')).1) +
    t * ((v k (nx i)).1 - (v k' i').1) with hJ1
  set J2 : ℝ := (1 - t) * ((v k i).2 - (v k' (nx i')).2) +
    t * ((v k (nx i)).2 - (v k' i').2) with hJ2
  have ej : (S.tr k i t).1 * vx (M := M) v k (M.base.seg k i t) +
        (S.tr k i t).2 * vy (M := M) v k (M.base.seg k i t) -
      ((S.tr k i t).1 * vx (M := M) v k' (M.base.seg k i t) +
        (S.tr k i t).2 * vy (M := M) v k' (M.base.seg k i t)) =
      (S.tr k i t).1 * J1 + (S.tr k i t).2 * J2 := by
    rw [ex, ey, ex', ey', hJ1, hJ2]; ring
  have en : (1 - t) * a + t * b = J1 * (M.d k i).1 + J2 * (M.d k i).2 := by
    rw [ha, hb, hJ1, hJ2]; ring
  rw [ej, en]
  have pos := M.d_sq_pos F.J_pos hi
  have nz : J1 * (M.d k i).2 - J2 * (M.d k i).1 = 0 := by
    rw [hJ1, hJ2]; linear_combination (1 - t) * n1 + t * n2
  have m1 := M.seg_mem k hi ht
  have m2 : M.base.seg k i t ∈ M.base.T k' := by
    rw [← rev t]
    exact M.seg_mem k' hin ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have sh1 : |(S.tr k i t).1 * (M.d k i).1 + (S.tr k i t).2 * (M.d k i).2| ≤
      M.c k * (((M.d k i).1 : ℝ) ^ 2 + ((M.d k i).2 : ℝ) ^ 2) :=
    shear_le (by exact_mod_cast F.c_nonneg) (S.yield k hk _ m1) _ _
  have sh2 : |(S.tr k i t).1 * (M.d k i).1 + (S.tr k i t).2 * (M.d k i).2| ≤
      M.c k' * (((M.d k i).1 : ℝ) ^ 2 + ((M.d k i).2 : ℝ) ^ 2) := by
    have tr : S.tr k i t = forceR (pt (M.d k i)) (S.xx k' (M.base.seg k i t))
        (S.yy k' (M.base.seg k i t)) (S.xy k' (M.base.seg k i t)) := S.shared k hk i hi h0 t ht
    rw [tr]
    exact shear_le (by exact_mod_cast F'.c_nonneg) (S.yield k' hkn _ m2) _ _
  refine tang_le pos nz ?_
  rw [hc, min_mul_of_nonneg _ _ pos.le]
  exact le_min sh1 sh2

/-- The divergence theorem for `σ v` on triangle `k`: the power of the stress inside is the
power through the sides and the power of the loads per area. -/
lemma work_k (h : M.velOk v = true) {k : ℕ} (hk : k < M.base.n) :
    ∫ z in M.base.T k,
        (S.xx k z * (M.fit k fun i => (v k i).1).2.1 +
          S.xy k z * ((M.fit k fun i => (v k i).1).2.2 + (M.fit k fun i => (v k i).2).2.1) +
          S.yy k z * (M.fit k fun i => (v k i).2).2.2) =
      (S.Sd v k 0 + S.Sd v k 1 + S.Sd v k 2) +
        (lam * M.intLin k (M.fit k fun i => dot (M.body k) (v k i)) +
          M.intLin k (M.fit k fun i => dot (M.weight k) (v k i))) := by
  have F := M.velFacts h hk
  set a := M.fit k fun i => (v k i).1 with ha
  set b := M.fit k fun i => (v k i).2 with hb
  have cx : Continuous (vx (M := M) v k) := continuous_lin3 _
  have cy : Continuous (vy (M := M) v k) := continuous_lin3 _
  have K := M.base.T_compact k
  have hJ : 0 < DivTri.J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) := by
    have : (0 : ℝ) < (M.J k : ℝ) := by exact_mod_cast F.J_pos
    simp only [Mesh.J, HyperTri.Mesh.Jq] at this
    push_cast at this
    simpa [DivTri.J, pt] using this
  obtain ⟨c1, c2, c3⟩ := S.cont k hk
  set F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    S.xx k z • lin3' a + vx (M := M) v k z • S.xx' k z +
      (S.xy k z • lin3' b + vy (M := M) v k z • S.xy' k z)
  set G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    S.xy k z • lin3' a + vx (M := M) v k z • S.xy' k z +
      (S.yy k z • lin3' b + vy (M := M) v k z • S.yy' k z)
  have dF : ∀ z ∈ M.base.TO k,
      HasFDerivAt (fun z => S.xx k z * vx (M := M) v k z + S.xy k z * vy (M := M) v k z)
        (F' z) z := fun z hz =>
    ((S.diff k hk z hz).1.mul (hasFDerivAt_lin3 a z)).add
      ((S.diff k hk z hz).2.2.mul (hasFDerivAt_lin3 b z))
  have dG : ∀ z ∈ M.base.TO k,
      HasFDerivAt (fun z => S.xy k z * vx (M := M) v k z + S.yy k z * vy (M := M) v k z)
        (G' z) z := fun z hz =>
    ((S.diff k hk z hz).2.2.mul (hasFDerivAt_lin3 a z)).add
      ((S.diff k hk z hz).2.1.mul (hasFDerivAt_lin3 b z))
  have ic : ∀ {f g : ℝ × ℝ → ℝ}, ContinuousOn f (M.base.T k) → Continuous g →
      IntegrableOn (fun z => f z * g z) (M.base.T k) := fun hf hg =>
    (hf.mul hg.continuousOn).integrableOn_compact K
  have ip : ∀ (g : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ), Continuous g →
      w ∈ [S.xx' k, S.yy' k, S.xy' k] → ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
      IntegrableOn (fun z => g z * w z e) (M.base.T k) := by
    intro g w hg hw e he
    have i := S.integ k hk w hw
    have iw : IntegrableOn (fun z => w z e) (M.base.T k) := by
      rcases he with rfl | rfl
      exacts [i.1, i.2]
    exact iw.continuousOn_mul hg.continuousOn K
  have iF : ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
      IntegrableOn (fun z => F' z e) (M.base.T k) := by
    intro e he
    have i1 := ic (g := fun _ => lin3' a e) c1 continuous_const
    have i2 := ip _ (S.xx' k) cx (by simp) e he
    have i3 := ic (g := fun _ => lin3' b e) c3 continuous_const
    have i4 := ip _ (S.xy' k) cy (by simp) e he
    exact (i1.add i2).add (i3.add i4)
  have iG : ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
      IntegrableOn (fun z => G' z e) (M.base.T k) := by
    intro e he
    have i1 := ic (g := fun _ => lin3' a e) c3 continuous_const
    have i2 := ip _ (S.xy' k) cx (by simp) e he
    have i3 := ic (g := fun _ => lin3' b e) c2 continuous_const
    have i4 := ip _ (S.yy' k) cy (by simp) e he
    exact (i1.add i2).add (i3.add i4)
  have div := integral_div_tri hJ
    (F := fun z => S.xx k z * vx (M := M) v k z + S.xy k z * vy (M := M) v k z)
    (G := fun z => S.xy k z * vx (M := M) v k z + S.yy k z * vy (M := M) v k z)
    (F' := F') (G' := G')
    ((c1.mul cx.continuousOn).add (c3.mul cy.continuousOn))
    ((c3.mul cx.continuousOn).add (c2.mul cy.continuousOn))
    dF dG (iF _ (Or.inl rfl)) (iF _ (Or.inr rfl)) (iG _ (Or.inl rfl)) (iG _ (Or.inr rfl))
  change ∫ z in M.base.T k, (F' z (1, 0) + G' z (0, 1)) = S.Sd v k 0 + S.Sd v k 1 + S.Sd v k 2
    at div
  set bx := M.fit k fun i => dot (M.body k) (v k i)
  set wx := M.fit k fun i => dot (M.weight k) (v k i)
  have eload : ∀ (f : ℚ × ℚ) (z : ℝ × ℝ), lin3 (M.fit k fun i => dot f (v k i)) z =
      f.1 * vx (M := M) v k z + f.2 * vy (M := M) v k z := fun f z =>
    M.fit_add k f.1 f.2 (fun i => (v k i).1) (fun i => (v k i).2) z
  have il : ∀ c : ℚ × ℚ × ℚ, IntegrableOn (lin3 c) (M.base.T k) := fun c =>
    (continuous_lin3 c).continuousOn.integrableOn_compact K
  have e1 : ∫ z in M.base.T k, (S.xx k z * a.2.1 + S.xy k z * (a.2.2 + b.2.1) +
        S.yy k z * b.2.2) =
      ∫ z in M.base.T k, ((F' z (1, 0) + G' z (0, 1)) + (lam * lin3 bx z + lin3 wx z)) := by
    refine setIntegral_congr_fun (M.base.T_meas k) fun z hz => ?_
    have h1 := S.balx k hk z hz
    have h2 := S.baly k hk z hz
    simp only [F', G', add_apply, smul_apply, smul_eq_mul, lin3'_10, lin3'_01, bx, wx, eload]
    linear_combination (-(vx (M := M) v k z)) * h1 - (vy (M := M) v k z) * h2
  have iL : IntegrableOn (fun z => lam * lin3 bx z + lin3 wx z) (M.base.T k) :=
    ((il bx).const_mul lam).add (il wx)
  have iA : IntegrableOn (fun z => F' z (1, 0) + G' z (0, 1)) (M.base.T k) :=
    (iF _ (Or.inl rfl)).add (iG _ (Or.inr rfl))
  rw [e1, integral_add iA iL, div,
    integral_add ((il bx).const_mul lam) (il wx), integral_const_mul,
    M.integral_lin3 F.J_pos, M.integral_lin3 F.J_pos]

/-- The power of the stress inside triangle `k` is at most the plastic work there. -/
lemma inner_le (h : M.velOk v = true) {k : ℕ} (hk : k < M.base.n) :
    ∫ z in M.base.T k,
        (S.xx k z * (M.fit k fun i => (v k i).1).2.1 +
          S.xy k z * ((M.fit k fun i => (v k i).1).2.2 + (M.fit k fun i => (v k i).2).2.1) +
          S.yy k z * (M.fit k fun i => (v k i).2).2.2) ≤ (M.inner v k : ℚ) := by
  have F := M.velFacts h hk
  set a := M.fit k fun i => (v k i).1 with ha
  set b := M.fit k fun i => (v k i).2 with hb
  set q : ℚ := (a.2.1 - b.2.2) * (a.2.1 - b.2.2) + (a.2.2 + b.2.1) * (a.2.2 + b.2.1) with hq
  set R := Mesh.sqrtUpQ q with hR
  obtain ⟨R0, Rq⟩ := Mesh.sqrtUpQ_spec q
  have hc : (0 : ℝ) ≤ M.c k := by exact_mod_cast F.c_nonneg
  obtain ⟨c1, c2, c3⟩ := S.cont k hk
  have K := M.base.T_compact k
  have e : ((M.inner v k : ℚ) : ℝ) = ∫ _ in M.base.T k, (M.c k : ℝ) * R := by
    have one : ∫ _ in M.base.T k, (1 : ℝ) = M.intLin k (1, 0, 0) := by
      rw [← M.integral_lin3 F.J_pos]
      exact setIntegral_congr_fun (M.base.T_meas k) fun z _ => by simp [lin3]
    have i : ((M.inner v k : ℚ) : ℝ) = (M.c k : ℝ) * R * (M.intLin k (1, 0, 0) : ℝ) := by
      simp only [Mesh.inner, ← ha, ← hb, ← hq, ← hR]
      push_cast
      ring
    rw [i, ← one, ← integral_const_mul]
    simp
  rw [e]
  refine setIntegral_mono_on ?_ (continuousOn_const.integrableOn_compact K) (M.base.T_meas k)
    fun z hz => ?_
  · exact (((c1.mul continuousOn_const).add (c3.mul continuousOn_const)).add
      (c2.mul continuousOn_const)).integrableOn_compact K
  · have hdiv : (a.2.1 : ℝ) + b.2.2 = 0 := by exact_mod_cast F.div
    have hR2 : ((a.2.1 : ℝ) - b.2.2) ^ 2 + ((a.2.2 : ℝ) + b.2.1) ^ 2 ≤ (R : ℝ) ^ 2 := by
      have h : ((q : ℚ) : ℝ) ≤ ((R * R : ℚ) : ℝ) := by exact_mod_cast Rq
      rw [hq] at h
      push_cast at h
      nlinarith
    exact work_le hc (by exact_mod_cast R0) (S.yield k hk z hz) hdiv hR2

/-- The power of the loads through the sides, beside what is counted as slip. -/
noncomputable def gap (k i : ℕ) : ℝ :=
  S.Sd v k i - (lam * M.sideW M.live v k i + M.sideW M.dead v k i)

/-- **Over all sides, what the stress puts in beside the loads is at least minus the work of
slipping.** -/
lemma sum_gap (h : M.velOk v = true) :
    -∑ x ∈ Finset.range M.base.n ×ˢ Finset.range 3, ((M.slip v x.1 x.2 : ℚ) : ℝ) ≤
      ∑ x ∈ Finset.range M.base.n ×ˢ Finset.range 3, S.gap v x.1 x.2 := by
  set I := Finset.range M.base.n ×ˢ Finset.range 3
  set σ : ℕ × ℕ → ℕ × ℕ := fun x =>
    if M.base.kind x.1 x.2 = 0 then M.base.nbr x.1 x.2 else x with hσ
  have mem : ∀ x ∈ I, x.1 < M.base.n ∧ x.2 < 3 := by
    intro x hx; simpa [I] using hx
  have G : ∀ x ∈ I, M.Geo x.1 x.2 := fun x hx =>
    (M.velFacts h (mem x hx).1).geo x.2 (mem x hx).2
  have σmem : ∀ x ∈ I, σ x ∈ I := by
    intro x hx
    by_cases h0 : M.base.kind x.1 x.2 = 0
    · rw [hσ]; simpa [h0, I] using (G x hx).nbr_lt h0
    · simpa [hσ, h0] using hx
  have σσ : ∀ x ∈ I, σ (σ x) = x := by
    intro x hx
    by_cases h0 : M.base.kind x.1 x.2 = 0
    · simp only [hσ, ite_eq_left h0, (G x hx).nbr_kind h0, (G x hx).nbr_nbr h0, ite_true]
    · simp only [hσ, ite_eq_right h0]
  have reindex : ∀ f : ℕ × ℕ → ℝ, ∑ x ∈ I, f (σ x) = ∑ x ∈ I, f x := fun f =>
    Finset.sum_nbij' σ σ σmem σmem σσ σσ fun _ _ => rfl
  have pair : ∀ x ∈ I, -(((M.slip v x.1 x.2 : ℚ) : ℝ) +
      ((M.slip v (σ x).1 (σ x).2 : ℚ) : ℝ)) ≤ S.gap v x.1 x.2 + S.gap v (σ x).1 (σ x).2 := by
    intro x hx
    obtain ⟨hk, hi⟩ := mem x hx
    have zero : ∀ k i : ℕ, M.base.kind k i = 0 → S.gap v k i = S.Sd v k i := by
      intro k i h0
      have z : ∀ f, M.sideW f v k i = 0 := fun f => by
        simp [Mesh.sideW, sideWork, h0]
      simp [gap, z]
    by_cases h0 : M.base.kind x.1 x.2 = 0
    · have e : σ x = M.base.nbr x.1 x.2 := by simp [hσ, h0]
      rw [e, zero _ _ h0, zero _ _ ((G x hx).nbr_kind h0)]
      exact (abs_le.1 (S.Sd_shared v h hk hi h0)).1
    · have e : σ x = x := by simp [hσ, h0]
      rw [e]
      suffices -((M.slip v x.1 x.2 : ℚ) : ℝ) ≤ S.gap v x.1 x.2 by linarith
      have kl := (G x hx).kind_le
      have k123 : M.base.kind x.1 x.2 = 1 ∨ M.base.kind x.1 x.2 = 2 ∨
          M.base.kind x.1 x.2 = 3 := by omega
      have nos : M.base.kind x.1 x.2 ≠ 2 → M.slip v x.1 x.2 = 0 := fun h2 => by
        simp [slip, h0, h2]
      have load : M.base.kind x.1 x.2 = 1 ∨ M.base.kind x.1 x.2 = 3 →
          -((M.slip v x.1 x.2 : ℚ) : ℝ) ≤ S.gap v x.1 x.2 := fun h13 => by
        rw [nos (by omega), gap, S.Sd_load v h hk hi h13]; simp
      rcases k123 with h1 | h2 | h3
      · exact load (Or.inl h1)
      · have z : ∀ f, M.sideW f v x.1 x.2 = 0 := fun f => by
          simp [Mesh.sideW, sideWork, h2]
        rw [gap, z, z, mul_zero, add_zero, sub_zero]
        exact (abs_le.1 (S.Sd_fixed v h hk hi h2)).1
      · exact load (Or.inr h3)
  have tot := Finset.sum_le_sum pair
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    reindex fun x => ((M.slip v x.1 x.2 : ℚ) : ℝ), reindex fun x => S.gap v x.1 x.2] at tot
  linarith

include S in
/-- **No stress field exists above the load factor of a checked mechanism**: the collapse load
factor is at most `hi`. -/
theorem le_of_upperOk {hi : ℚ} (h : M.upperOk v hi = true) : lam ≤ hi := by
  simp only [upperOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hw⟩, hl⟩ := h
  have sumR : ∀ f : ℕ → ℚ, ((Par.sum f (List.range M.base.n) : ℚ) : ℝ) =
      ∑ k ∈ Finset.range M.base.n, ((f k : ℚ) : ℝ) := fun f => by
    rw [Par.sum_range]; push_cast; rfl
  have three : ∀ f : ℕ → ℝ, f 0 + f 1 + f 2 = ∑ i ∈ Finset.range 3, f i := fun f => by
    simp [Finset.sum_range_succ]
  -- each triangle: the work of the loads is at most the plastic work inside, less the gaps
  have tri : ∀ k ∈ Finset.range M.base.n,
      lam * ((M.workTri M.live M.body v k : ℚ) : ℝ) +
          ((M.workTri M.dead M.weight v k : ℚ) : ℝ) ≤
        ((M.inner v k : ℚ) : ℝ) - ∑ i ∈ Finset.range 3, S.gap v k i := by
    intro k hk
    rw [Finset.mem_range] at hk
    have w := S.work_k v hv hk
    have i := S.inner_le v hv hk
    rw [w] at i
    have e : ∀ (f : ℕ → ℕ → ℚ × ℚ) (b : ℕ → ℚ × ℚ), ((M.workTri f b v k : ℚ) : ℝ) =
        M.sideW f v k 0 + M.sideW f v k 1 + M.sideW f v k 2 +
          (M.intLin k (M.fit k fun i => dot (b k) (v k i)) : ℝ) := fun f b => by
      simp only [workTri, Mesh.sideW]; push_cast; ring
    rw [← three, e, e]
    simp only [gap]
    linarith
  have tot := Finset.sum_le_sum tri
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_product' (f := fun k i => S.gap v k i)] at tot
  have gaps := S.sum_gap v hv
  -- the plastic work
  have loss : ∑ k ∈ Finset.range M.base.n, ((M.inner v k : ℚ) : ℝ) +
      ∑ x ∈ Finset.range M.base.n ×ˢ Finset.range 3, ((M.slip v x.1 x.2 : ℚ) : ℝ) ≤
        ((M.loss v : ℚ) : ℝ) := by
    rw [Finset.sum_product' (f := fun k i => ((M.slip v k i : ℚ) : ℝ)),
      ← Finset.sum_add_distrib, Mesh.loss, sumR]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← three]
    have := HyperTri.Mesh.le_upBits (M.inner v k + (M.slip v k 0 + M.slip v k 1 + M.slip v k 2))
    rw [← lossTri] at this
    exact_mod_cast this
  have wl : ((M.work M.live M.body v : ℚ) : ℝ) =
      ∑ k ∈ Finset.range M.base.n, ((M.workTri M.live M.body v k : ℚ) : ℝ) := sumR _
  have wd : ((M.work M.dead M.weight v : ℚ) : ℝ) =
      ∑ k ∈ Finset.range M.base.n, ((M.workTri M.dead M.weight v k : ℚ) : ℝ) := sumR _
  rw [← wl, ← wd] at tot
  have pos : (0 : ℝ) < ((M.work M.live M.body v : ℚ) : ℝ) := by exact_mod_cast hw
  have lim : ((M.loss v : ℚ) : ℝ) - ((M.work M.dead M.weight v : ℚ) : ℝ) ≤
      (hi : ℝ) * ((M.work M.live M.body v : ℚ) : ℝ) := by exact_mod_cast hl
  exact le_of_mul_le_mul_right (by linarith) pos

end Field

end TriCollapse

end Englib
