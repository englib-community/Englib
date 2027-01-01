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

The model: a body in plane strain made of a rigid, perfectly plastic material with the
Mohr–Coulomb yield condition `√((σxx − σyy)² + 4 σxy²) ≤ 2 c − (σxx + σyy) sin φ` (tension is
positive; `c` is the cohesion times `cos φ`) and the associated flow rule, with small
displacements. Without friction (`φ = 0`) this is Tresca with shear strength `c`, or von Mises in
plane strain with `c = σ_y / √3`. The strength and the friction may differ between triangles. The
body carries forces on its sides and per area, some multiplied by a load factor `λ` and some
always there (`TriCollapse.Mesh`). A side is free or loaded, fixed, or a roller.

A **stress field** at load factor `λ` (`Field`) is a stress in balance with the loads that
nowhere exceeds the strength. By the bound theorems of limit analysis (`LimitAnalysis` for bars
and beams), a ductile body carries the load factor `λ` when such a field exists.

* **Lower bound** (`Mesh.nonempty_field`): stresses linear on each triangle that pass the exact
  checks of `Mesh.stressOk` are such a field, at every point of the body and not only at the
  corners.
* **Upper bound** (`Field.le_of_upperOk`): a velocity linear on each triangle, which may jump
  across the sides, that passes `Mesh.upperOk` shows that no stress field exists above a load
  factor: its plastic work is less than the work the loads would put in. Without friction the
  velocity keeps the volume and jumps only along a side; with friction the volume grows and a jump
  opens, as the associated flow rule asks.

Together they bracket the collapse load factor. The checks use fractions only: the yield condition
and the flow rule are comparisons of squares, and without friction the square root in the work
inside a triangle is rounded up and checked.

What the upper bound covers: stress fields that are continuous up to the sides of each triangle
of the mesh, with integrable derivatives inside; they may jump across the sides. A field with a
fan of stresses at a point (a discontinuity at a corner) or a jump inside a triangle is not
covered by this theorem.

What is not checked here: that the triangles do not overlap (the checker proves it with
`Englib.Core.FiniteElement.TriCover`); that the material is ductile enough; large displacements,
buckling and fracture. With friction, real soils often dilate less than the associated flow rule
says (non-associated flow); the upper bound still holds for them, but the lower bound need not.
This says nothing about the safety of a real structure.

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

/-- The work per time of the traction of a stress within the strength, on a jump `(W1, W2)`
across a side `d`, is at most the plastic work of the jump: `c` times the slip without friction
(the jump then does not open), `c / sin φ` times the opening with friction (the jump then opens at
least `tan φ` times as far as it slips). -/
lemma jump_le {c s sxx syy sxy d1 d2 W1 W2 : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hroom : 0 ≤ 2 * c - (sxx + syy) * s)
    (hy : (sxx - syy) ^ 2 + 4 * sxy ^ 2 ≤ (2 * c - (sxx + syy) * s) ^ 2)
    (hd : 0 < d1 ^ 2 + d2 ^ 2) (h0 : s = 0 → W1 * d2 - W2 * d1 = 0)
    (h1 : s ≠ 0 → 0 ≤ W1 * d2 - W2 * d1 ∧
      s ^ 2 * (W1 * d1 + W2 * d2) ^ 2 ≤ (1 - s ^ 2) * (W1 * d2 - W2 * d1) ^ 2) :
    (forceR (d1, d2) sxx syy sxy).1 * W1 + (forceR (d1, d2) sxx syy sxy).2 * W2 ≤
      if s = 0 then c * |W1 * d1 + W2 * d2| else c / s * (W1 * d2 - W2 * d1) := by
  set L := d1 ^ 2 + d2 ^ 2 with hL
  set op := W1 * d2 - W2 * d1 with hop
  set sl := W1 * d1 + W2 * d2 with hsl
  set p := (sxx + syy) / 2 with hp
  set A := (sxx - syy) / 2 * (d2 ^ 2 - d1 ^ 2) - 2 * sxy * (d1 * d2) with hA
  set B := (sxx - syy) * (d1 * d2) + sxy * (d2 ^ 2 - d1 ^ 2) with hB
  set R := (c - p * s) * L with hR
  have R0 : 0 ≤ R := mul_nonneg (by rw [hp]; linarith) hd.le
  have AB : A ^ 2 + B ^ 2 ≤ R ^ 2 := by
    have e : A ^ 2 + B ^ 2 = ((sxx - syy) ^ 2 + 4 * sxy ^ 2) / 4 * L ^ 2 := by
      rw [hA, hB, hL]; ring
    have e2 : R ^ 2 = (2 * c - (sxx + syy) * s) ^ 2 / 4 * L ^ 2 := by rw [hR, hp]; ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  -- the work, split along the side and across it
  have split : ((forceR (d1, d2) sxx syy sxy).1 * W1 + (forceR (d1, d2) sxx syy sxy).2 * W2) * L =
      (p * L + A) * op + B * sl := by
    simp only [forceR, hL, hop, hsl, hp, hA, hB]; ring
  refine le_of_mul_le_mul_right ?_ hd
  rw [split]
  split_ifs with hz
  · have op0 : op = 0 := h0 hz
    have RL : R = c * L := by rw [hR, hz]; ring
    have Bc : |B| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg A]) R0
    have : B * sl ≤ R * |sl| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right Bc (abs_nonneg _))
    rw [op0, mul_zero, zero_add]
    rw [RL] at this
    linarith
  · obtain ⟨op0, flow⟩ := h1 hz
    have sp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
    have q : 0 < 1 - s ^ 2 := by nlinarith
    have Ac : |A| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg B]) R0
    have As : 0 ≤ R - A * s := by
      have := mul_le_mul (le_abs_self A |>.trans Ac) hs1.le hs0 R0
      linarith
    have Bb : B ^ 2 * (1 - s ^ 2) ≤ (R - A * s) ^ 2 := by
      have h1 : B ^ 2 ≤ R ^ 2 - A ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 q.le
      nlinarith [sq_nonneg (R * s - A)]
    have key : s * (B * sl) ≤ (R - A * s) * op := by
      refine le_of_sq_le_sq ?_ (mul_nonneg As op0)
      have h3 := mul_le_mul Bb flow (by positivity) (sq_nonneg _)
      refine le_of_mul_le_mul_right ?_ q
      calc (s * (B * sl)) ^ 2 * (1 - s ^ 2) = B ^ 2 * (1 - s ^ 2) * (s ^ 2 * sl ^ 2) := by ring
        _ ≤ (R - A * s) ^ 2 * ((1 - s ^ 2) * op ^ 2) := h3
        _ = ((R - A * s) * op) ^ 2 * (1 - s ^ 2) := by ring
    have e : c / s * op * L = (p * L + A) * op + (R - A * s) * op / s := by
      rw [hR]; field_simp; ring
    have : B * sl ≤ (R - A * s) * op / s := by
      rw [le_div_iff₀ sp]; linarith
    linarith

/-- **Within the strength, the work of a stress on a flow that follows the flow rule is at most
the plastic work**: `c R` without friction, for a flow that keeps the volume and whose rate of
shearing is at most `R`; `c / sin φ` times the growth of the volume with friction. -/
lemma work_le {c s sxx syy sxy ex ey g R : ℝ} (hc : 0 ≤ c) (hs0 : 0 ≤ s)
    (hroom : 0 ≤ 2 * c - (sxx + syy) * s)
    (hy : (sxx - syy) ^ 2 + 4 * sxy ^ 2 ≤ (2 * c - (sxx + syy) * s) ^ 2)
    (h0 : s = 0 → ex + ey = 0 ∧ 0 ≤ R ∧ (ex - ey) ^ 2 + g ^ 2 ≤ R ^ 2)
    (h1 : s ≠ 0 → 0 ≤ ex + ey ∧ s ^ 2 * ((ex - ey) ^ 2 + g ^ 2) ≤ (ex + ey) ^ 2) :
    sxx * ex + sxy * g + syy * ey ≤ if s = 0 then c * R else c / s * (ex + ey) := by
  have e : sxx * ex + sxy * g + syy * ey =
      (sxx + syy) / 2 * (ex + ey) + ((sxx - syy) / 2 * (ex - ey) + sxy * g) := by ring
  have cs : ((sxx - syy) / 2 * (ex - ey) + sxy * g) ^ 2 ≤
      (((sxx - syy) ^ 2 + 4 * sxy ^ 2) / 4) * ((ex - ey) ^ 2 + g ^ 2) := by
    nlinarith [sq_nonneg ((sxx - syy) / 2 * g - sxy * (ex - ey))]
  set r := c - (sxx + syy) / 2 * s with hr
  have r0 : 0 ≤ r := by rw [hr]; linarith
  have yr : ((sxx - syy) ^ 2 + 4 * sxy ^ 2) / 4 ≤ r ^ 2 := by
    have e2 : r ^ 2 = (2 * c - (sxx + syy) * s) ^ 2 / 4 := by rw [hr]; ring
    rw [e2]; linarith
  rw [e]
  split_ifs with hz
  · obtain ⟨div, R0, hR⟩ := h0 hz
    have rc : r = c := by rw [hr, hz]; ring
    rw [div, mul_zero, zero_add]
    refine le_of_sq_le_sq ?_ (mul_nonneg hc R0)
    have := mul_le_mul yr hR (by positivity) (sq_nonneg r)
    rw [rc] at this
    nlinarith
  · obtain ⟨D0, flow⟩ := h1 hz
    have sp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
    have key : s * ((sxx - syy) / 2 * (ex - ey) + sxy * g) ≤ r * (ex + ey) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg r0 D0)
      have h2 := mul_le_mul yr flow (by positivity) (sq_nonneg r)
      have h3 := mul_le_mul_of_nonneg_left cs (sq_nonneg s)
      nlinarith
    have e3 : c / s * (ex + ey) = (sxx + syy) / 2 * (ex + ey) + r * (ex + ey) / s := by
      rw [hr]; field_simp; ring
    have : (sxx - syy) / 2 * (ex - ey) + sxy * g ≤ r * (ex + ey) / s := by
      rw [le_div_iff₀ sp]; linarith
    linarith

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
    0 ≤ 2 * (M.c k : ℝ) - (xx k z + yy k z) * M.s k ∧
      (xx k z - yy k z) ^ 2 + 4 * xy k z ^ 2 ≤
        (2 * (M.c k : ℝ) - (xx k z + yy k z) * M.s k) ^ 2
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
  mat : M.materialOk k = true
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

lemma mat_facts {k : ℕ} (h : M.materialOk k = true) :
    (0 : ℝ) ≤ M.c k ∧ (0 : ℝ) ≤ M.s k ∧ (M.s k : ℝ) < 1 := by
  simp only [materialOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2, by exact_mod_cast h.2⟩

/-- A mean, with weights, of vectors each no longer than its own bound is no longer than the
mean of the bounds. -/
lemma mean_le {w0 w1 w2 a0 a1 a2 b0 b1 b2 t0 t1 t2 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1)
    (h2 : 0 ≤ w2) (u0 : 0 ≤ t0) (u1 : 0 ≤ t1) (u2 : 0 ≤ t2) (c0 : a0 ^ 2 + b0 ^ 2 ≤ t0 ^ 2)
    (c1 : a1 ^ 2 + b1 ^ 2 ≤ t1 ^ 2) (c2 : a2 ^ 2 + b2 ^ 2 ≤ t2 ^ 2) :
    (w0 * a0 + w1 * a1 + w2 * a2) ^ 2 + (w0 * b0 + w1 * b1 + w2 * b2) ^ 2 ≤
      (w0 * t0 + w1 * t1 + w2 * t2) ^ 2 := by
  have pair : ∀ x y p q t u : ℝ, 0 ≤ t → 0 ≤ u → x ^ 2 + y ^ 2 ≤ t ^ 2 →
      p ^ 2 + q ^ 2 ≤ u ^ 2 → x * p + y * q ≤ t * u := by
    intro x y p q t u ht hu h h'
    refine le_of_sq_le_sq ?_ (mul_nonneg ht hu)
    have := mul_le_mul h h' (by positivity) (sq_nonneg t)
    nlinarith [sq_nonneg (x * q - y * p)]
  have p01 := mul_le_mul_of_nonneg_left (pair _ _ _ _ _ _ u0 u1 c0 c1) (mul_nonneg h0 h1)
  have p02 := mul_le_mul_of_nonneg_left (pair _ _ _ _ _ _ u0 u2 c0 c2) (mul_nonneg h0 h2)
  have p12 := mul_le_mul_of_nonneg_left (pair _ _ _ _ _ _ u1 u2 c1 c2) (mul_nonneg h1 h2)
  have q0 := mul_le_mul_of_nonneg_left c0 (sq_nonneg w0)
  have q1 := mul_le_mul_of_nonneg_left c1 (sq_nonneg w1)
  have q2 := mul_le_mul_of_nonneg_left c2 (sq_nonneg w2)
  nlinarith

/-- The yield condition holds inside a triangle when it holds at its corners. -/
lemma yield_inside {s : Stresses} {lam : ℚ} {k : ℕ} (F : M.StressFacts s lam k) {z : ℝ × ℝ}
    (hz : z ∈ M.base.T k) :
    let X := lin3 (M.fit k fun i => (s k i).1) z
    let Y := lin3 (M.fit k fun i => (s k i).2.1) z
    let T := lin3 (M.fit k fun i => (s k i).2.2) z
    0 ≤ 2 * (M.c k : ℝ) - (X + Y) * M.s k ∧
      (X - Y) ^ 2 + 4 * T ^ 2 ≤ (2 * (M.c k : ℝ) - (X + Y) * M.s k) ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨hs, ht, hst⟩ := hq
  have hJ := F.J_pos.ne'
  intro X Y T
  have val : ∀ f : ℕ → ℚ, lin3 (M.fit k f)
      (phi (pt (M.base.p k 0)) (pt (M.base.p k 1)) (pt (M.base.p k 2)) q) =
      (1 - q.1 - q.2) * f 0 + q.1 * f 1 + q.2 * f 2 := fun f => M.fit_phi hJ f q.1 q.2
  set w0 : ℝ := 1 - q.1 - q.2 with hw0
  have h0 : 0 ≤ w0 := by rw [hw0]; linarith
  set t : ℕ → ℝ := fun i => 2 * (M.c k : ℝ) - (((s k i).1 : ℝ) + (s k i).2.1) * M.s k with ht'
  have corner : ∀ i < 3, 0 ≤ t i ∧
      (((s k i).1 : ℝ) - (s k i).2.1) ^ 2 + (2 * ((s k i).2.2 : ℝ)) ^ 2 ≤ t i ^ 2 := by
    intro i hi
    have h := F.yield i hi
    simp only [yieldOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have a : (0 : ℝ) ≤ 2 * (M.c k : ℝ) - (((s k i).1 : ℝ) + (s k i).2.1) * M.s k := by
      exact_mod_cast h.1
    have b : ((((s k i).1 : ℝ) - (s k i).2.1) * (((s k i).1 : ℝ) - (s k i).2.1) +
        4 * (((s k i).2.2 : ℝ) * (s k i).2.2)) ≤
        (2 * (M.c k : ℝ) - (((s k i).1 : ℝ) + (s k i).2.1) * M.s k) *
          (2 * (M.c k : ℝ) - (((s k i).1 : ℝ) + (s k i).2.1) * M.s k) := by exact_mod_cast h.2
    exact ⟨a, by simp only [ht']; linarith⟩
  have c0 := corner 0 (by omega)
  have c1 := corner 1 (by omega)
  have c2 := corner 2 (by omega)
  have room : 2 * (M.c k : ℝ) - (X + Y) * M.s k = w0 * t 0 + q.1 * t 1 + q.2 * t 2 := by
    simp only [X, Y, val, ht', hw0]; ring
  have diff : X - Y = w0 * (((s k 0).1 : ℝ) - (s k 0).2.1) +
      q.1 * (((s k 1).1 : ℝ) - (s k 1).2.1) + q.2 * (((s k 2).1 : ℝ) - (s k 2).2.1) := by
    simp only [X, Y, val]; ring
  have shear : 2 * T = w0 * (2 * ((s k 0).2.2 : ℝ)) + q.1 * (2 * ((s k 1).2.2 : ℝ)) +
      q.2 * (2 * ((s k 2).2.2 : ℝ)) := by
    simp only [T, val]; ring
  refine ⟨?_, ?_⟩
  · rw [room]
    have := mul_nonneg h0 c0.1
    have := mul_nonneg hs c1.1
    have := mul_nonneg ht c2.1
    linarith
  · rw [room, show (X - Y) ^ 2 + 4 * T ^ 2 = (X - Y) ^ 2 + (2 * T) ^ 2 by ring, diff, shear]
    exact mean_le h0 hs ht c0.1 c1.1 c2.1 c0.2 c1.2 c2.2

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
  mat : M.materialOk k = true
  flow : M.flowOk v k = true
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

lemma int_lerp (p q : ℝ) : ∫ t in (0 : ℝ)..1, ((1 - t) * p + t * q) = (p + q) / 2 := by
  have e : (fun t : ℝ => (1 - t) * p + t * q) = fun t => p + t * (q - p) := by ext t; ring
  rw [e, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [intervalIntegral.integral_mul_const]
  ring

/-- A jump `W` across the side `d` that follows the flow rule of a material with friction
`sin φ = s`: how far it opens is `W1 d2 − W2 d1`, how far it slips `W · d`. -/
def FlowsR (s d1 d2 W1 W2 : ℝ) : Prop :=
  (s = 0 → W1 * d2 - W2 * d1 = 0) ∧ (s ≠ 0 → 0 ≤ W1 * d2 - W2 * d1 ∧
    s ^ 2 * (W1 * d1 + W2 * d2) ^ 2 ≤ (1 - s ^ 2) * (W1 * d2 - W2 * d1) ^ 2)

/-- The plastic work per time of such a jump. -/
noncomputable def costR (c s d1 d2 W1 W2 : ℝ) : ℝ :=
  if s = 0 then c * |W1 * d1 + W2 * d2| else c / s * (W1 * d2 - W2 * d1)

lemma flows_cast {m : ℕ} {k i : ℕ} {own other : ℚ × ℚ}
    (h : M.flows m (M.jump k i own other) = true) :
    FlowsR (M.s m) (M.d k i).1 (M.d k i).2 ((other.1 : ℝ) - own.1) ((other.2 : ℝ) - own.2) := by
  unfold flows jump at h
  by_cases hz : M.s m = 0
  · rw [ite_eq_left hz, decide_eq_true_eq] at h
    refine ⟨fun _ => ?_, fun a => absurd (by exact_mod_cast hz) a⟩
    exact_mod_cast h
  · rw [ite_eq_right hz, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hz' : (M.s m : ℝ) ≠ 0 := by exact_mod_cast hz
    refine ⟨fun a => absurd a hz', fun _ => ⟨by exact_mod_cast h1, ?_⟩⟩
    have h2' : ((M.s m : ℝ) * M.s m *
        ((((other.1 : ℝ) - own.1) * (M.d k i).1 + ((other.2 : ℝ) - own.2) * (M.d k i).2) *
          (((other.1 : ℝ) - own.1) * (M.d k i).1 + ((other.2 : ℝ) - own.2) * (M.d k i).2))) ≤
        (1 - (M.s m : ℝ) * M.s m) *
          ((((other.1 : ℝ) - own.1) * (M.d k i).2 - ((other.2 : ℝ) - own.2) * (M.d k i).1) *
            (((other.1 : ℝ) - own.1) * (M.d k i).2 - ((other.2 : ℝ) - own.2) * (M.d k i).1)) := by
      have := h2
      simp only [dot] at this
      exact_mod_cast this
    simpa only [sq] using h2'

lemma cost_cast {m : ℕ} {k i : ℕ} {own other : ℚ × ℚ} :
    ((M.cost m (M.jump k i own other) : ℚ) : ℝ) = costR (M.c m) (M.s m) (M.d k i).1 (M.d k i).2
      ((other.1 : ℝ) - own.1) ((other.2 : ℝ) - own.2) := by
  unfold cost costR jump
  by_cases hz : M.s m = 0
  · have hz' : (M.s m : ℝ) = 0 := by exact_mod_cast hz
    rw [ite_eq_left hz, ite_eq_left hz']
    simp only [absQ, dot, ← abs.eq_1]
    push_cast
    rfl
  · have hz' : (M.s m : ℝ) ≠ 0 := by exact_mod_cast hz
    rw [ite_eq_right hz, ite_eq_right hz']
    push_cast
    rfl

/-- **Along a side, the work of the traction on the jump is at most the plastic work**: the jump
goes linearly from one end to the other, and follows the flow rule at both. -/
lemma int_jump {c s d1 d2 : ℝ} (hc : 0 ≤ c) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hd : 0 < d1 ^ 2 + d2 ^ 2) {xx yy xy : ℝ → ℝ} (cx : ContinuousOn xx (Icc 0 1))
    (cy : ContinuousOn yy (Icc 0 1)) (cz : ContinuousOn xy (Icc 0 1))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * c - (xx t + yy t) * s ∧
      (xx t - yy t) ^ 2 + 4 * xy t ^ 2 ≤ (2 * c - (xx t + yy t) * s) ^ 2)
    {a1 a2 b1 b2 : ℝ} (fa : FlowsR s d1 d2 a1 a2) (fb : FlowsR s d1 d2 b1 b2) :
    ∫ t in (0 : ℝ)..1,
        ((forceR (d1, d2) (xx t) (yy t) (xy t)).1 * ((1 - t) * a1 + t * b1) +
          (forceR (d1, d2) (xx t) (yy t) (xy t)).2 * ((1 - t) * a2 + t * b2)) ≤
      (costR c s d1 d2 a1 a2 + costR c s d1 d2 b1 b2) / 2 := by
  rw [← int_lerp]
  refine intervalIntegral.integral_mono_on zero_le_one ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have f1 : ContinuousOn (fun t => (forceR (d1, d2) (xx t) (yy t) (xy t)).1) (Icc 0 1) :=
      (cx.mul continuousOn_const).sub (cz.mul continuousOn_const)
    have f2 : ContinuousOn (fun t => (forceR (d1, d2) (xx t) (yy t) (xy t)).2) (Icc 0 1) :=
      (cz.mul continuousOn_const).sub (cy.mul continuousOn_const)
    exact (f1.mul (Continuous.continuousOn (by fun_prop))).add
      (f2.mul (Continuous.continuousOn (by fun_prop)))
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  set W1 := (1 - t) * a1 + t * b1 with hW1
  set W2 := (1 - t) * a2 + t * b2 with hW2
  have eop : W1 * d2 - W2 * d1 = (1 - t) * (a1 * d2 - a2 * d1) + t * (b1 * d2 - b2 * d1) := by
    rw [hW1, hW2]; ring
  have esl : W1 * d1 + W2 * d2 = (1 - t) * (a1 * d1 + a2 * d2) + t * (b1 * d1 + b2 * d2) := by
    rw [hW1, hW2]; ring
  have h0 : s = 0 → W1 * d2 - W2 * d1 = 0 := fun hz => by
    rw [eop, fa.1 hz, fb.1 hz]; ring
  have h1 : s ≠ 0 → 0 ≤ W1 * d2 - W2 * d1 ∧
      s ^ 2 * (W1 * d1 + W2 * d2) ^ 2 ≤ (1 - s ^ 2) * (W1 * d2 - W2 * d1) ^ 2 := fun hz => by
    obtain ⟨oa, qa⟩ := fa.2 hz
    obtain ⟨ob, qb⟩ := fb.2 hz
    have o : 0 ≤ W1 * d2 - W2 * d1 := by
      rw [eop]; exact add_nonneg (mul_nonneg t1 oa) (mul_nonneg t0 ob)
    refine ⟨o, ?_⟩
    have q : 0 ≤ 1 - s ^ 2 := by nlinarith
    set r := Real.sqrt (1 - s ^ 2) with hr
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have r2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt q
    have end_ : ∀ x y : ℝ, 0 ≤ y → s ^ 2 * x ^ 2 ≤ (1 - s ^ 2) * y ^ 2 → s * |x| ≤ r * y := by
      intro x y y0 h
      refine le_of_sq_le_sq ?_ (mul_nonneg r0 y0)
      rw [mul_pow, mul_pow, sq_abs, r2]
      exact h
    have ha := mul_le_mul_of_nonneg_left (end_ _ _ oa qa) t1
    have hb := mul_le_mul_of_nonneg_left (end_ _ _ ob qb) t0
    have tri : s * |W1 * d1 + W2 * d2| ≤ r * (W1 * d2 - W2 * d1) := by
      have h := abs_add_le ((1 - t) * (a1 * d1 + a2 * d2)) (t * (b1 * d1 + b2 * d2))
      rw [abs_mul, abs_mul, abs_of_nonneg t1, abs_of_nonneg t0, ← esl] at h
      have := mul_le_mul_of_nonneg_left h hs0
      rw [eop]
      linarith
    have := pow_le_pow_left₀ (mul_nonneg hs0 (abs_nonneg _)) tri 2
    rwa [mul_pow, mul_pow, sq_abs, r2] at this
  obtain ⟨room, y⟩ := hy t ht
  refine (jump_le hs0 hs1 room y hd h0 h1).trans ?_
  unfold costR
  split_ifs with hz
  · rw [esl]
    have h := abs_add_le ((1 - t) * (a1 * d1 + a2 * d2)) (t * (b1 * d1 + b2 * d2))
    rw [abs_mul, abs_mul, abs_of_nonneg t1, abs_of_nonneg t0] at h
    have := mul_le_mul_of_nonneg_left h hc
    linarith
  · rw [eop]
    exact le_of_eq (by ring)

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
      simp only [velSideOk, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide,
        ite_false, ite_true, Bool.and_eq_true] at hs
      have q1 := of_decide_eq_true hs.1
      have q2 := of_decide_eq_true hs.2
      simp only [jumps, h3, show (3 : ℕ) ≠ 0 by decide, ite_false, jump] at q1 q2
      have m1 : (0 - ((v k i).1 : ℝ)) * (M.d k i).2 - (0 - (v k i).2) * (M.d k i).1 = 0 := by
        exact_mod_cast q1
      have m2 : (0 - ((v k (nx i)).1 : ℝ)) * (M.d k i).2 -
          (0 - (v k (nx i)).2) * (M.d k i).1 = 0 := by exact_mod_cast q2
      have n1 : ((v k i).1 : ℝ) * (M.d k i).2 - (v k i).2 * (M.d k i).1 = 0 := by
        linear_combination -m1
      have n2 : ((v k (nx i)).1 : ℝ) * (M.d k i).2 - (v k (nx i)).2 * (M.d k i).1 = 0 := by
        linear_combination -m2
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

/-- On a fixed side, the power through the side is at least minus the plastic work of the jump
to the support. -/
lemma Sd_fixed (h : M.velOk v = true) {k i : ℕ} (hk : k < M.base.n) (hi : i < 3)
    (h2 : M.base.kind k i = 2) : -((M.slip v k i : ℚ) : ℝ) ≤ S.Sd v k i := by
  have F := M.velFacts h hk
  have hs := F.side i hi
  simp only [velSideOk, h2, show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true] at hs
  have ej : M.jumps v k i = (M.jump k i (v k i) (0, 0), M.jump k i (v k (nx i)) (0, 0)) := by
    simp only [jumps, h2, show (2 : ℕ) ≠ 0 by decide, ite_false]
  simp only [flowsBoth, ej, Bool.and_eq_true] at hs
  have fa := M.flows_cast hs.1
  have fb := M.flows_cast hs.2
  obtain ⟨c0, s0, s1⟩ := M.mat_facts F.mat
  have e : ((M.slip v k i : ℚ) : ℝ) =
      (((M.cost k (M.jump k i (v k i) (0, 0)) : ℚ) : ℝ) +
        ((M.cost k (M.jump k i (v k (nx i)) (0, 0)) : ℚ) : ℝ)) / 2 := by
    simp only [slip, h2, show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true, costBoth, ej]
    push_cast
    rfl
  rw [e, M.cost_cast, M.cost_cast, neg_le]
  obtain ⟨cx, cy, cz⟩ := S.cont k hk
  have hseg : Continuous (M.base.seg k i) := by unfold HyperTri.Mesh.seg; fun_prop
  have mt : MapsTo (M.base.seg k i) (Icc 0 1) (M.base.T k) := fun t ht => M.seg_mem k hi ht
  have main := Mesh.int_jump c0 s0 s1 (M.d_sq_pos F.J_pos hi)
    (xx := fun t => S.xx k (M.base.seg k i t)) (yy := fun t => S.yy k (M.base.seg k i t))
    (xy := fun t => S.xy k (M.base.seg k i t)) (cx.comp hseg.continuousOn mt)
    (cy.comp hseg.continuousOn mt) (cz.comp hseg.continuousOn mt)
    (fun t ht => S.yield k hk _ (mt ht)) fa fb
  refine le_trans (le_of_eq ?_) main
  rw [S.Sd_eq, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  obtain ⟨ex, ey⟩ := v_seg (M := M) v F.J_pos.ne' hi t
  have etr : S.tr k i t = forceR (((M.d k i).1 : ℝ), ((M.d k i).2 : ℝ))
      (S.xx k (M.base.seg k i t)) (S.yy k (M.base.seg k i t)) (S.xy k (M.base.seg k i t)) := rfl
  simp only [ex, ey, etr, Rat.cast_zero]
  ring

/-- The two sides of a cut see the same jump. -/
lemma _root_.Englib.TriCollapse.Mesh.jump_back {k i : ℕ} (h : M.Geo k i) (h0 : M.base.kind k i = 0)
    (own other : ℚ × ℚ) :
    M.jump (M.base.nbr k i).1 (M.base.nbr k i).2 own other = M.jump k i other own := by
  have q : M.p (M.base.nbr k i).1 (nx (M.base.nbr k i).2) = M.p k i := h.nbr_Q h0
  have r : M.p (M.base.nbr k i).1 (M.base.nbr k i).2 = M.p k (nx i) := h.nbr_P h0
  have back : M.d (M.base.nbr k i).1 (M.base.nbr k i).2 = (-(M.d k i).1, -(M.d k i).2) := by
    unfold d
    rw [q, r, neg_sub, neg_sub]
  unfold jump
  rw [back]
  simp only [dot]
  ext <;> simp <;> ring

/-- On a shared side, the two triangles count the same work of slipping, in a material whose
flow rule the jump follows. -/
lemma _root_.Englib.TriCollapse.Mesh.slip_shared (M : Mesh) (v : Velocities)
    (h : M.velOk v = true) {k i : ℕ} (hk : k < M.base.n) (hi : i < 3)
    (h0 : M.base.kind k i = 0) : ∃ m, (m = k ∨ m = (M.base.nbr k i).1) ∧
      M.flowsBoth m (M.jumps v k i) = true ∧
      M.slip v k i = M.costBoth m (M.jumps v k i) / 4 ∧
      M.slip v (M.base.nbr k i).1 (M.base.nbr k i).2 = M.costBoth m (M.jumps v k i) / 4 := by
  have F := M.velFacts h hk
  have G := F.geo i hi
  set k' := (M.base.nbr k i).1 with hk'
  set i' := (M.base.nbr k i).2 with hi'
  have kk : M.base.kind k' i' = 0 := G.nbr_kind h0
  have nn : M.base.nbr k' i' = (k, i) := G.nbr_nbr h0
  have q : M.p k' (nx i') = M.p k i := G.nbr_Q h0
  have swapped : M.jumps v k' i' = ((M.jumps v k i).2, (M.jumps v k i).1) := by
    have a : (M.base.nbr k' i').1 = k := by rw [nn]
    have b : (M.base.nbr k' i').2 = i := by rw [nn]
    simp only [jumps, kk, h0, ite_true, a, b, ← hk', ← hi']
    have j : ∀ own other, M.jump k' i' own other = M.jump k i other own :=
      fun own other => M.jump_back G h0 own other
    rw [j, j]
  have fb : ∀ m, M.flowsBoth m (M.jumps v k' i') = M.flowsBoth m (M.jumps v k i) := fun m => by
    rw [swapped]; exact Bool.and_comm _ _
  have cb : ∀ m, M.costBoth m (M.jumps v k' i') = M.costBoth m (M.jumps v k i) := fun m => by
    rw [swapped]; exact add_comm _ _
  have hs := F.side i hi
  simp only [velSideOk, h0, ite_true, Bool.or_eq_true, ← hk'] at hs
  have e1 : M.slip v k i = (if M.flowsBoth k (M.jumps v k i) then
      if M.flowsBoth k' (M.jumps v k i) then
        min (M.costBoth k (M.jumps v k i)) (M.costBoth k' (M.jumps v k i))
      else M.costBoth k (M.jumps v k i)
      else M.costBoth k' (M.jumps v k i)) / 4 := by
    simp only [slip, h0, ite_true, ← hk']
  have e2 : M.slip v k' i' = (if M.flowsBoth k' (M.jumps v k i) then
      if M.flowsBoth k (M.jumps v k i) then
        min (M.costBoth k' (M.jumps v k i)) (M.costBoth k (M.jumps v k i))
      else M.costBoth k' (M.jumps v k i)
      else M.costBoth k (M.jumps v k i)) / 4 := by
    have a : (M.base.nbr k' i').1 = k := by rw [nn]
    simp only [slip, kk, ite_true, a, fb, cb]
  rcases Bool.eq_false_or_eq_true (M.flowsBoth k (M.jumps v k i)) with p | p <;>
    rcases Bool.eq_false_or_eq_true (M.flowsBoth k' (M.jumps v k i)) with p' | p'
  · rcases le_total (M.costBoth k (M.jumps v k i)) (M.costBoth k' (M.jumps v k i)) with le | le
    · exact ⟨k, Or.inl rfl, p, by rw [e1, p, p']; simp [le], by rw [e2, p, p']; simp [le]⟩
    · exact ⟨k', Or.inr rfl, p', by rw [e1, p, p']; simp [le], by rw [e2, p, p']; simp [le]⟩
  · exact ⟨k, Or.inl rfl, p, by rw [e1, p, p']; simp, by rw [e2, p, p']; simp⟩
  · exact ⟨k', Or.inr rfl, p', by rw [e1, p, p']; simp, by rw [e2, p, p']; simp⟩
  · simp [p, p'] at hs

/-- On a shared side, the powers of the two triangles add up to at least minus the plastic work
of the jump between them. -/
lemma Sd_shared (h : M.velOk v = true) {k i : ℕ} (hk : k < M.base.n) (hi : i < 3)
    (h0 : M.base.kind k i = 0) :
    -(((M.slip v k i : ℚ) : ℝ) +
        ((M.slip v (M.base.nbr k i).1 (M.base.nbr k i).2 : ℚ) : ℝ)) ≤
      S.Sd v k i + S.Sd v (M.base.nbr k i).1 (M.base.nbr k i).2 := by
  have F := M.velFacts h hk
  have G := F.geo i hi
  obtain ⟨m, hm, fm, sk, sk'⟩ := M.slip_shared v h hk hi h0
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
    (S.int_side hk hi (vxc k) (vyc k)) (S.int_side hk hi (vxc k') (vyc k')), neg_le,
    ← intervalIntegral.integral_neg]
  -- the material `m`, whose stress gives the same traction on the side
  have mn : m < M.base.n := by rcases hm with rfl | rfl <;> assumption
  have Fm := M.velFacts h mn
  have msg : MapsTo (M.base.seg k i) (Icc 0 1) (M.base.T m) := by
    intro t ht
    rcases hm with rfl | rfl
    · exact M.seg_mem _ hi ht
    · rw [← rev t]
      exact M.seg_mem _ hin ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have trm : ∀ t ∈ Icc (0 : ℝ) 1, S.tr k i t = forceR (((M.d k i).1 : ℝ), ((M.d k i).2 : ℝ))
      (S.xx m (M.base.seg k i t)) (S.yy m (M.base.seg k i t)) (S.xy m (M.base.seg k i t)) := by
    intro t ht
    rcases hm with rfl | rfl
    · rfl
    · exact S.shared k hk i hi h0 t ht
  have ej : M.jumps v k i = (M.jump k i (v k i) (v k' (nx i')),
      M.jump k i (v k (nx i)) (v k' i')) := by
    simp only [jumps, h0, ite_true, ← hk', ← hi']
  have fm' := fm
  simp only [flowsBoth, ej, Bool.and_eq_true] at fm'
  have fa := M.flows_cast fm'.1
  have fb := M.flows_cast fm'.2
  obtain ⟨c0, s0, s1⟩ := M.mat_facts Fm.mat
  have e : ((M.slip v k i : ℚ) : ℝ) + ((M.slip v k' i' : ℚ) : ℝ) =
      (((M.cost m (M.jump k i (v k i) (v k' (nx i'))) : ℚ) : ℝ) +
        ((M.cost m (M.jump k i (v k (nx i)) (v k' i')) : ℚ) : ℝ)) / 2 := by
    rw [sk, sk']
    simp only [costBoth, ej]
    push_cast
    ring
  rw [e, M.cost_cast, M.cost_cast]
  obtain ⟨cx, cy, cz⟩ := S.cont m mn
  have hseg : Continuous (M.base.seg k i) := by unfold HyperTri.Mesh.seg; fun_prop
  have main := Mesh.int_jump c0 s0 s1 (M.d_sq_pos F.J_pos hi)
    (xx := fun t => S.xx m (M.base.seg k i t)) (yy := fun t => S.yy m (M.base.seg k i t))
    (xy := fun t => S.xy m (M.base.seg k i t)) (cx.comp hseg.continuousOn msg)
    (cy.comp hseg.continuousOn msg) (cz.comp hseg.continuousOn msg)
    (fun t ht => S.yield m mn _ (msg ht)) fa fb
  refine le_trans (le_of_eq ?_) main
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨ex, ey⟩ := v_seg (M := M) v F.J_pos.ne' hi t
  have ex' := (v_seg (M := M) v F'.J_pos.ne' hin (1 - t)).1
  have ey' := (v_seg (M := M) v F'.J_pos.ne' hin (1 - t)).2
  rw [rev] at ex' ey'
  simp only [ex, ey, ex', ey', trm t ht]
  ring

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
  have fl := F.flow
  unfold flowOk at fl
  set a := M.fit k fun i => (v k i).1 with ha
  set b := M.fit k fun i => (v k i).2 with hb
  set q : ℚ := (a.2.1 - b.2.2) * (a.2.1 - b.2.2) + (a.2.2 + b.2.1) * (a.2.2 + b.2.1) with hq
  set R := Mesh.sqrtUpQ q with hR
  obtain ⟨R0, Rq⟩ := Mesh.sqrtUpQ_spec q
  obtain ⟨hc, s0, _⟩ := M.mat_facts F.mat
  obtain ⟨c1, c2, c3⟩ := S.cont k hk
  have K := M.base.T_compact k
  set P : ℚ := if M.s k = 0 then M.c k * R else M.c k / M.s k * (a.2.1 + b.2.2) with hP
  have e : ((M.inner v k : ℚ) : ℝ) = ∫ _ in M.base.T k, (P : ℝ) := by
    have one : ∫ _ in M.base.T k, (1 : ℝ) = M.intLin k (1, 0, 0) := by
      rw [← M.integral_lin3 F.J_pos]
      exact setIntegral_congr_fun (M.base.T_meas k) fun z _ => by simp [lin3]
    have i : ((M.inner v k : ℚ) : ℝ) = (P : ℝ) * (M.intLin k (1, 0, 0) : ℝ) := by
      simp only [Mesh.inner, ← ha, ← hb, ← hq, ← hR, ← hP, Rat.cast_mul]
    rw [i, ← one, ← integral_const_mul]
    simp
  rw [e]
  refine setIntegral_mono_on ?_ (continuousOn_const.integrableOn_compact K) (M.base.T_meas k)
    fun z hz => ?_
  · exact (((c1.mul continuousOn_const).add (c3.mul continuousOn_const)).add
      (c2.mul continuousOn_const)).integrableOn_compact K
  · obtain ⟨room, y⟩ := S.yield k hk z hz
    have h0 : (M.s k : ℝ) = 0 → (a.2.1 : ℝ) + b.2.2 = 0 ∧ (0 : ℝ) ≤ R ∧
        ((a.2.1 : ℝ) - b.2.2) ^ 2 + ((a.2.2 : ℝ) + b.2.1) ^ 2 ≤ (R : ℝ) ^ 2 := by
      intro hz
      have hz' : M.s k = 0 := by exact_mod_cast hz
      rw [ite_eq_left hz', decide_eq_true_eq] at fl
      have h : ((q : ℚ) : ℝ) ≤ ((R * R : ℚ) : ℝ) := by exact_mod_cast Rq
      rw [hq] at h
      push_cast at h
      exact ⟨by exact_mod_cast fl, by exact_mod_cast R0, by nlinarith⟩
    have h1 : (M.s k : ℝ) ≠ 0 → (0 : ℝ) ≤ (a.2.1 : ℝ) + b.2.2 ∧
        (M.s k : ℝ) ^ 2 * (((a.2.1 : ℝ) - b.2.2) ^ 2 + ((a.2.2 : ℝ) + b.2.1) ^ 2) ≤
          ((a.2.1 : ℝ) + b.2.2) ^ 2 := by
      intro hz
      have hz' : M.s k ≠ 0 := by exact_mod_cast hz
      rw [ite_eq_right hz', Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at fl
      obtain ⟨g, f⟩ := fl
      have f' : ((M.s k : ℝ) * M.s k * (((a.2.1 : ℝ) - b.2.2) * ((a.2.1 : ℝ) - b.2.2) +
          ((a.2.2 : ℝ) + b.2.1) * ((a.2.2 : ℝ) + b.2.1))) ≤
          ((a.2.1 : ℝ) + b.2.2) * ((a.2.1 : ℝ) + b.2.2) := by exact_mod_cast f
      exact ⟨by exact_mod_cast g, by simpa only [sq] using f'⟩
    refine (TriCollapse.work_le hc s0 room y h0 h1).trans (le_of_eq ?_)
    by_cases hz : M.s k = 0
    · have hz' : (M.s k : ℝ) = 0 := by exact_mod_cast hz
      rw [ite_eq_left hz', hP, ite_eq_left hz, Rat.cast_mul]
    · have hz' : (M.s k : ℝ) ≠ 0 := by exact_mod_cast hz
      rw [ite_eq_right hz', hP, ite_eq_right hz]
      push_cast
      rfl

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
      exact S.Sd_shared v h hk hi h0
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
        exact S.Sd_fixed v h hk hi h2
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
