/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Tet.Defs
public import Englib.Core.Poly.Three
public import Englib.Core.Poly.Tri
public import Englib.Core.FiniteElement.DivTet

/-!
# Polynomials on tetrahedra: values on a face and exact integrals

Checkers on meshes of tetrahedra need two things, computed exactly with fractions:
* the values of a polynomial in `x`, `y` and `z` on one face of a tetrahedron, as a polynomial in
  the position `(s, t)` on the face (the point `P + s (Q − P) + t (R − P)` for corners `P`, `Q`,
  `R`);
* the integral of a polynomial over a tetrahedron.

The integral comes from the divergence theorem on a tetrahedron (`DivTet.integral_div_tet`): take
`G` with `∂G/∂z = p`; then the integral of `p` is a sum of four integrals over the faces, which
are integrals of polynomials in two variables over the reference triangle.

## Main definitions

* `PolyTet.pt P`: the point with rational coordinates `P`, as a real point.
* `PolyTet.onFace P Q R p`: the polynomial in `(s, t)` giving `p` on the face.
* `PolyTet.intTet p P0 P1 P2 P3`: the integral over the tetrahedron, computed with fractions.
* `PolyTet.intMul p r P0 P1 P2 P3`: the integral of a product, much faster when both factors have
  degree 1 at most.

## Main statements

* `PolyTet.ev_onFace`: `onFace` gives the values of `p` on the face.
* `PolyTet.integral_tet`: **`intTet` is the integral over the tetrahedron**, when `J > 0`.
* `PolyTet.integral_mul`: **`intMul` is the integral of the product**, when `J > 0`.

## Summary

- Contents: polynomials on tetrahedra
- Results: values on a face, and **the exact integral over a tetrahedron**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace PolyTet

open DivTet (P3 E tet tetO fp fi face dot cross J)

/-- The point with rational coordinates `P`, as a real point. -/
def pt (P : ℚ × ℚ × ℚ) : P3 := ((P.1 : ℝ), ((P.2.1 : ℝ), (P.2.2 : ℝ)))

lemma ev_sub1 (l : List (List ℚ)) (v : ℝ × ℝ) : ∀ q : List ℚ,
    Poly2.ev (sub1 l q) v = Poly.ev q (Poly2.ev l v)
  | [] => by simp [sub1, Poly.ev, Poly2.ev]
  | c :: q => by
    simp only [sub1, Poly2.ev_add, Poly2.ev_mul, ev_sub1 l v q, Poly2.ev, Poly.ev]
    ring

lemma ev_sub2 (l m : List (List ℚ)) (v : ℝ × ℝ) : ∀ q : List (List ℚ),
    Poly2.ev (sub2 l m q) v = Poly2.ev q (Poly2.ev l v, Poly2.ev m v)
  | [] => by simp [sub2, Poly2.ev]
  | r :: q => by
    simp only [sub2, Poly2.ev_add, Poly2.ev_mul, ev_sub2 l m v q, ev_sub1]
    simp only [Poly2.ev]

lemma ev_sub3 (k l m : List (List ℚ)) (v : ℝ × ℝ) : ∀ p : List (List (List ℚ)),
    Poly2.ev (sub3 k l m p) v = Poly3.ev p (Poly2.ev k v, (Poly2.ev l v, Poly2.ev m v))
  | [] => by simp [sub3, Poly2.ev, Poly3.ev]
  | r :: p => by
    simp only [sub3, Poly2.ev_add, Poly2.ev_mul, ev_sub3 k l m v p, ev_sub2, Poly3.ev]

lemma ev_lin (a b c : ℚ) (v : ℝ × ℝ) :
    Poly2.ev (lin a b c) v = a + (v.1 * (b - a) + v.2 * (c - a)) := by
  simp only [lin, Poly2.ev, Poly.ev]
  push_cast
  ring

/-! ### Polynomials of degree 1 at most -/

lemma ev1_split (q : List ℚ) (t : ℝ) : Poly.ev q t = q.getD 0 0 + t * Poly.ev (q.drop 1) t := by
  cases q <;> simp [Poly.ev]

lemma ev2_split (q : List (List ℚ)) (v : ℝ × ℝ) :
    Poly2.ev q v = Poly.ev (q.getD 0 []) v.2 + v.1 * Poly2.ev (q.drop 1) v := by
  cases q <;> simp [Poly2.ev, Poly.ev]

lemma ev3_split (p : List (List (List ℚ))) (w : P3) :
    Poly3.ev p w = Poly2.ev (p.getD 0 []) w.2 + w.1 * Poly3.ev (p.drop 1) w := by
  cases p <;> simp [Poly3.ev, Poly2.ev]

lemma ev_zero1 {q : List ℚ} (h : zero1 q = true) (t : ℝ) : Poly.ev q t = 0 :=
  Poly2.ev_eq_zero_of_isZero1 q h t

/-- What `isLin` says: `p` is `c + a₁ x + a₂ y + a₃ z`. -/
lemma ev_isLin {p : List (List (List ℚ))} (h : isLin p = true) (w : P3) : Poly3.ev p w =
    coef p 0 0 0 + (w.1 * coef p 1 0 0 + (w.2.1 * coef p 0 1 0 + w.2.2 * coef p 0 0 1)) := by
  simp only [isLin, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have g : ∀ {α : Type} (l : List α) (d : α), (l.drop 1).getD 0 d = l.getD 1 d := fun l d => by
    simp [List.getD]
  rw [ev3_split, ev3_split (p.drop 1), g, List.drop_drop, Poly3.ev_eq_zero_of_isZero _ h6,
    ev2_split (p.getD 0 []), ev2_split ((p.getD 0 []).drop 1), g, List.drop_drop,
    Poly2.ev_eq_zero_of_isZero _ h3, ev2_split (p.getD 1 []), Poly2.ev_eq_zero_of_isZero _ h5,
    ev1_split ((p.getD 0 []).getD 0 []), ev1_split (((p.getD 0 []).getD 0 []).drop 1), g,
    List.drop_drop, ev_zero1 h1, ev1_split ((p.getD 0 []).getD 1 []), ev_zero1 h2,
    ev1_split ((p.getD 1 []).getD 0 []), ev_zero1 h4]
  simp only [coef]
  ring

lemma valLin_eq {p : List (List (List ℚ))} (h : isLin p = true) (z : ℚ × ℚ × ℚ) :
    (valLin p z : ℝ) = Poly3.ev p (pt z) := by
  rw [ev_isLin h, valLin]; simp only [pt]; push_cast; ring

/-- What `isQuad` says: `p` has ten coefficients. -/
lemma ev_isQuad {p : List (List (List ℚ))} (h : isQuad p = true) (w : P3) : Poly3.ev p w =
    coef p 0 0 0 + w.1 * (coef p 1 0 0 + w.1 * coef p 2 0 0 + w.2.1 * coef p 1 1 0 +
      w.2.2 * coef p 1 0 1) + w.2.1 * (coef p 0 1 0 + w.2.1 * coef p 0 2 0 +
        w.2.2 * coef p 0 1 1) + w.2.2 * (coef p 0 0 1 + w.2.2 * coef p 0 0 2) := by
  simp only [isQuad, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have g : ∀ {α : Type} (l : List α) (n : ℕ) (d : α), (l.drop n).getD 0 d = l.getD n d :=
    fun l n d => by simp [List.getD]
  have e1 : ∀ (q : List ℚ) (t : ℝ), Poly.ev q t =
      q.getD 0 0 + t * (q.getD 1 0 + t * (q.getD 2 0 + t * Poly.ev (q.drop 3) t)) := by
    intro q t
    rw [ev1_split q, ev1_split (q.drop 1), g, List.drop_drop, ev1_split (q.drop (1 + 1)), g,
      List.drop_drop]
  have e2 : ∀ (q : List (List ℚ)) (v : ℝ × ℝ), Poly2.ev q v = Poly.ev (q.getD 0 []) v.2 +
      v.1 * (Poly.ev (q.getD 1 []) v.2 + v.1 * (Poly.ev (q.getD 2 []) v.2 +
        v.1 * Poly2.ev (q.drop 3) v)) := by
    intro q v
    rw [ev2_split q, ev2_split (q.drop 1), g, List.drop_drop, ev2_split (q.drop (1 + 1)), g,
      List.drop_drop]
  have d1 : ∀ (q : List ℚ) (t : ℝ), Poly.ev q t = q.getD 0 0 + t * Poly.ev (q.drop 1) t :=
    ev1_split
  have d2 : ∀ (q : List ℚ) (t : ℝ), Poly.ev q t =
      q.getD 0 0 + t * (q.getD 1 0 + t * Poly.ev (q.drop 2) t) := by
    intro q t
    rw [ev1_split q, ev1_split (q.drop 1), g, List.drop_drop]
  rw [ev3_split, ev3_split (p.drop 1), g, List.drop_drop, ev3_split (p.drop (1 + 1)), g,
    List.drop_drop, Poly3.ev_eq_zero_of_isZero _ h10, e2 (p.getD 0 []),
    Poly2.ev_eq_zero_of_isZero _ h4, e1 ((p.getD 0 []).getD 0 []), ev_zero1 h1,
    d2 ((p.getD 0 []).getD 1 []), ev_zero1 h2, d1 ((p.getD 0 []).getD 2 []), ev_zero1 h3,
    ev2_split (p.getD 1 []), ev2_split ((p.getD 1 []).drop 1), g, List.drop_drop,
    Poly2.ev_eq_zero_of_isZero _ h7, d2 ((p.getD 1 []).getD 0 []), ev_zero1 h5,
    d1 ((p.getD 1 []).getD 1 []), ev_zero1 h6, ev2_split (p.getD (1 + 1) []),
    Poly2.ev_eq_zero_of_isZero _ h9, d1 ((p.getD (1 + 1) []).getD 0 []), ev_zero1 h8]
  simp only [coef]
  ring

lemma valQuad_eq {p : List (List (List ℚ))} (h : isQuad p = true) (z : ℚ × ℚ × ℚ) :
    (valQuad p z : ℝ) = Poly3.ev p (pt z) := by
  rw [ev_isQuad h, valQuad]; simp only [pt]; push_cast; ring

/-- **`onFace` gives the values of `p` on the face with corners `P`, `Q`, `R`.** -/
theorem ev_onFace (P Q R : ℚ × ℚ × ℚ) (p : List (List (List ℚ))) (v : ℝ × ℝ) :
    Poly2.ev (onFace P Q R p) v = Poly3.ev p (fp (pt P) (pt Q) (pt R) v) := by
  unfold onFace
  split_ifs with h h2
  · rw [ev_lin, valLin_eq h, valLin_eq h, valLin_eq h, ev_isLin h, ev_isLin h, ev_isLin h,
      ev_isLin h]
    simp only [fp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    ring
  · simp only [quadOn, Poly2.ev, Poly.ev]
    push_cast
    simp only [valQuad_eq h2, ev_isQuad h2, half, pt, fp, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    push_cast
    ring
  · rw [ev_sub3, ev_lin, ev_lin, ev_lin]
    rfl

lemma ev_dz_antiZ : ∀ (p : List (List (List ℚ))) (w : P3),
    Poly3.ev (Poly3.dz (antiZ p)) w = Poly3.ev p w
  | [], w => by simp [antiZ, Poly3.dz, Poly3.ev]
  | q :: p, w => by
    have h := ev_dz_antiZ p w
    simp only [antiZ, Poly3.dz, List.map_cons, Poly3.ev] at h ⊢
    rw [PolyTri.ev_dy_antiY, h]

/-- `intRef` is the integral over the reference triangle. -/
lemma integral_ref (q : List (List ℚ)) : ∫ v in DivTri.T0, Poly2.ev q v = intRef q := by
  have hJ : 0 < DivTri.J (PolyTri.pt (0, 0)) (PolyTri.pt (1, 0)) (PolyTri.pt (0, 1)) := by
    simp [DivTri.J, PolyTri.pt]
  have h := PolyTri.integral_tri q hJ
  have e : DivTri.tri (PolyTri.pt (0, 0)) (PolyTri.pt (1, 0)) (PolyTri.pt (0, 1)) = DivTri.T0 := by
    have : DivTri.phi (PolyTri.pt (0, 0)) (PolyTri.pt (1, 0)) (PolyTri.pt (0, 1)) = id := by
      funext v
      rw [DivTri.phi_apply]
      ext <;> simp [PolyTri.pt]
    rw [DivTri.tri, this, image_id]
  rw [e] at h
  rw [h, intRef, PolyTri.intTriZ_eq]

/-- The derivative of the polynomial `p` at `w`, as a linear map. -/
noncomputable def dP (p : List (List (List ℚ))) (w : P3) : P3 →L[ℝ] ℝ :=
  Poly3.ev (Poly3.dx p) w • Poly3.ex + Poly3.ev (Poly3.dy p) w • Poly3.ey +
    Poly3.ev (Poly3.dz p) w • Poly3.ez

lemma dP_0 (p : List (List (List ℚ))) (w : P3) : dP p w (E 0) = Poly3.ev (Poly3.dx p) w := by
  simp [dP, E]

lemma dP_1 (p : List (List (List ℚ))) (w : P3) : dP p w (E 1) = Poly3.ev (Poly3.dy p) w := by
  simp [dP, E]

lemma dP_2 (p : List (List (List ℚ))) (w : P3) : dP p w (E 2) = Poly3.ev (Poly3.dz p) w := by
  simp [dP, E]

lemma dP_cont (p : List (List (List ℚ))) (j : Fin 3) : Continuous fun w => dP p w (E j) := by
  fin_cases j
  · simpa only [Fin.zero_eta, dP_0] using Poly3.continuous_ev (Poly3.dx p)
  · simpa only [Fin.mk_one, dP_1] using Poly3.continuous_ev (Poly3.dy p)
  · simpa only [Fin.reduceFinMk, dP_2] using Poly3.continuous_ev (Poly3.dz p)

/-- One face of `intTet`. -/
lemma face_z (A : List (List (List ℚ))) (P Q R : ℚ × ℚ × ℚ) :
    face ![fun _ => 0, fun _ => 0, Poly3.ev A] (pt P) (pt Q) (pt R) =
      ((crossZ P Q R * intRef (onFace P Q R A) : ℚ) : ℝ) := by
  rw [Rat.cast_mul, ← integral_ref, ← integral_const_mul, face, fi]
  refine setIntegral_congr_fun DivTri.T0_meas fun v _ => ?_
  simp only [dot, cross, ev_onFace, crossZ, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- **`intTet` is the integral over the tetrahedron**, when `J > 0`. -/
theorem integral_tet (p : List (List (List ℚ))) {P0 P1 P2 Q3 : ℚ × ℚ × ℚ}
    (hJ : 0 < J (pt P0) (pt P1) (pt P2) (pt Q3)) :
    ∫ w in tet (pt P0) (pt P1) (pt P2) (pt Q3), Poly3.ev p w = intTet p P0 P1 P2 Q3 := by
  set A := antiZ p with hA
  have hK := DivTet.tet_compact (pt P0) (pt P1) (pt P2) (pt Q3)
  have h := DivTet.integral_div_tet hJ (V := ![fun _ => 0, fun _ => 0, Poly3.ev A])
    (V' := ![fun _ => 0, fun _ => 0, dP A])
    (fun i => by
      fin_cases i
      · exact continuousOn_const
      · exact continuousOn_const
      · exact (Poly3.continuous_ev A).continuousOn)
    (fun i w _ => by
      fin_cases i
      · exact hasFDerivAt_const 0 w
      · exact hasFDerivAt_const 0 w
      · exact Poly3.hasFDerivAt_ev A w)
    (fun i j => by
      fin_cases i
      · exact integrableOn_zero
      · exact integrableOn_zero
      · exact (dP_cont A j).continuousOn.integrableOn_compact hK)
  rw [face_z, face_z, face_z, face_z] at h
  have e : ∀ w, Poly3.ev p w = ((![fun _ => 0, fun _ => 0, dP A] : Fin 3 → P3 → P3 →L[ℝ] ℝ) 0 w)
      (E 0) + ((![fun _ => 0, fun _ => 0, dP A] : Fin 3 → P3 → P3 →L[ℝ] ℝ) 1 w) (E 1) +
      ((![fun _ => 0, fun _ => 0, dP A] : Fin 3 → P3 → P3 →L[ℝ] ℝ) 2 w) (E 2) := fun w => by
    simp [dP_2, hA, ev_dz_antiZ]
  simp only [e]
  rw [h, intTet]
  push_cast
  ring

/-! ### The integral of a product of two polynomials of degree 1 -/

/-- The integral over the reference tetrahedron. -/
lemma integral_K0 (p : List (List (List ℚ))) : ∫ w in DivTet.K0, Poly3.ev p w =
    intTet p (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 0, 1) := by
  have hJ : 0 < J (pt (0, 0, 0)) (pt (1, 0, 0)) (pt (0, 1, 0)) (pt (0, 0, 1)) := by
    simp [J, DivTet.det3, cross, pt]
  have h := integral_tet p hJ
  have e : tet (pt (0, 0, 0)) (pt (1, 0, 0)) (pt (0, 1, 0)) (pt (0, 0, 1)) = DivTet.K0 := by
    have : DivTet.phi (pt (0, 0, 0)) (pt (1, 0, 0)) (pt (0, 1, 0)) (pt (0, 0, 1)) = id := by
      funext q
      rw [DivTet.phi, DivTet.L_apply]
      ext <;> simp [pt]
    rw [tet, this, image_id]
  rwa [e] at h

/-- The monomials of degree 2 at most: `1, x, y, z, x², y², z², x y, x z, y z`. -/
def mono : Fin 10 → List (List (List ℚ)) :=
  ![[[[1]]], [[], [[1]]], [[[], [1]]], [[[0, 1]]], [[], [], [[1]]], [[[], [], [1]]], [[[0, 0, 1]]],
    [[], [[], [1]]], [[], [[0, 1]]], [[[], [0, 1]]]]

/-- Their integrals over the reference tetrahedron. -/
def monoInt : Fin 10 → ℚ :=
  ![1 / 6, 1 / 24, 1 / 24, 1 / 24, 1 / 60, 1 / 60, 1 / 60, 1 / 120, 1 / 120, 1 / 120]

lemma mono_int (i : Fin 10) :
    intTet (mono i) (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 0, 1) = monoInt i := by
  revert i; decide +kernel

/-- The integral over the reference tetrahedron of the product of two functions
`p₀ + (p₁ − p₀) x + (p₂ − p₀) y + (p₃ − p₀) z`. -/
lemma integral_affine (p0 p1 p2 p3 r0 r1 r2 r3 : ℝ) : ∫ q in DivTet.K0,
    (p0 + (q.1 * (p1 - p0) + (q.2.1 * (p2 - p0) + q.2.2 * (p3 - p0)))) *
      (r0 + (q.1 * (r1 - r0) + (q.2.1 * (r2 - r0) + q.2.2 * (r3 - r0)))) =
    (p0 * r0 + p1 * r1 + p2 * r2 + p3 * r3 + (p0 + p1 + p2 + p3) * (r0 + r1 + r2 + r3)) / 120 := by
  set c : Fin 10 → ℝ := ![p0 * r0, p0 * (r1 - r0) + (p1 - p0) * r0,
    p0 * (r2 - r0) + (p2 - p0) * r0, p0 * (r3 - r0) + (p3 - p0) * r0, (p1 - p0) * (r1 - r0),
    (p2 - p0) * (r2 - r0), (p3 - p0) * (r3 - r0),
    (p1 - p0) * (r2 - r0) + (p2 - p0) * (r1 - r0), (p1 - p0) * (r3 - r0) + (p3 - p0) * (r1 - r0),
    (p2 - p0) * (r3 - r0) + (p3 - p0) * (r2 - r0)] with hc
  have e : ∀ q : P3, (p0 + (q.1 * (p1 - p0) + (q.2.1 * (p2 - p0) + q.2.2 * (p3 - p0)))) *
      (r0 + (q.1 * (r1 - r0) + (q.2.1 * (r2 - r0) + q.2.2 * (r3 - r0)))) =
      ∑ i, c i * Poly3.ev (mono i) q := by
    intro q
    simp [hc, Fin.sum_univ_succ, mono, Poly3.ev, Poly2.ev, Poly.ev]
    ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => ((Poly3.continuous_ev
    (mono i)).continuousOn.integrableOn_compact DivTet.K0_compact).const_mul (c i)]
  simp only [integral_const_mul, integral_K0, mono_int]
  simp [hc, Fin.sum_univ_succ, monoInt]
  ring

/-- The integrals of the products of two monomials of degree 2 at most over the reference
tetrahedron. -/
def monoMul : Fin 10 → Fin 10 → ℚ :=
  ![![1 / 6, 1 / 24, 1 / 24, 1 / 24, 1 / 60, 1 / 60, 1 / 60, 1 / 120, 1 / 120, 1 / 120],
    ![1 / 24, 1 / 60, 1 / 120, 1 / 120, 1 / 120, 1 / 360, 1 / 360, 1 / 360, 1 / 360, 1 / 720],
    ![1 / 24, 1 / 120, 1 / 60, 1 / 120, 1 / 360, 1 / 120, 1 / 360, 1 / 360, 1 / 720, 1 / 360],
    ![1 / 24, 1 / 120, 1 / 120, 1 / 60, 1 / 360, 1 / 360, 1 / 120, 1 / 720, 1 / 360, 1 / 360],
    ![1 / 60, 1 / 120, 1 / 360, 1 / 360, 1 / 210, 1 / 1260, 1 / 1260, 1 / 840, 1 / 840, 1 / 2520],
    ![1 / 60, 1 / 360, 1 / 120, 1 / 360, 1 / 1260, 1 / 210, 1 / 1260, 1 / 840, 1 / 2520, 1 / 840],
    ![1 / 60, 1 / 360, 1 / 360, 1 / 120, 1 / 1260, 1 / 1260, 1 / 210, 1 / 2520, 1 / 840, 1 / 840],
    ![1 / 120, 1 / 360, 1 / 360, 1 / 720, 1 / 840, 1 / 840, 1 / 2520, 1 / 1260, 1 / 2520,
      1 / 2520],
    ![1 / 120, 1 / 360, 1 / 720, 1 / 360, 1 / 840, 1 / 2520, 1 / 840, 1 / 2520, 1 / 1260,
      1 / 2520],
    ![1 / 120, 1 / 720, 1 / 360, 1 / 360, 1 / 2520, 1 / 840, 1 / 840, 1 / 2520, 1 / 2520,
      1 / 1260]]

lemma monoMul_int (i j : Fin 10) :
    intTet (Poly3.mul (mono i) (mono j)) (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 0, 1) =
      monoMul i j := by
  revert i j; decide +kernel

/-- The coefficients of a polynomial of degree 2 on the reference tetrahedron, from its ten
values. -/
def Ten.co (p : Ten) : Fin 10 → ℚ :=
  ![p.a, 4 * p.ab - 3 * p.a - p.b, 4 * p.ac - 3 * p.a - p.c, 4 * p.ad - 3 * p.a - p.d,
    2 * (p.a + p.b) - 4 * p.ab, 2 * (p.a + p.c) - 4 * p.ac, 2 * (p.a + p.d) - 4 * p.ad,
    4 * (p.a - p.ab - p.ac + p.bc), 4 * (p.a - p.ab - p.ad + p.bd),
    4 * (p.a - p.ac - p.ad + p.cd)]

lemma sum10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

lemma mul_eq (p r : Ten) :
    ∑ i, ∑ j, p.co i * r.co j * monoMul i j = p.mul r / 2520 := by
  simp only [sum10, Ten.co, Ten.mul, monoMul, Matrix.cons_val]
  ring

/-- The integral over the reference tetrahedron of the product of two polynomials of degree 2. -/
lemma integral_quad (p r : Ten) : ∫ q in DivTet.K0,
    (∑ i, (p.co i : ℝ) * Poly3.ev (mono i) q) * (∑ j, (r.co j : ℝ) * Poly3.ev (mono j) q) =
      (p.mul r / 2520 : ℚ) := by
  have e : ∀ q : P3, (∑ i, (p.co i : ℝ) * Poly3.ev (mono i) q) *
      (∑ j, (r.co j : ℝ) * Poly3.ev (mono j) q) = ∑ x : Fin 10 × Fin 10,
        ((p.co x.1 : ℝ) * r.co x.2) * Poly3.ev (Poly3.mul (mono x.1) (mono x.2)) q := by
    intro q
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Poly3.ev_mul]; ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => ((Poly3.continuous_ev
    _).continuousOn.integrableOn_compact DivTet.K0_compact).const_mul _]
  simp only [integral_const_mul, integral_K0, monoMul_int]
  rw [Fintype.sum_prod_type, ← mul_eq]
  push_cast
  rfl

/-- A polynomial of degree 2, on a tetrahedron, from its ten values. -/
lemma ev_ten {p : List (List (List ℚ))} (h : isQuad p = true) (P0 P1 P2 P3' : ℚ × ℚ × ℚ)
    (q : P3) : Poly3.ev p (DivTet.phi (pt P0) (pt P1) (pt P2) (pt P3') q) =
      ∑ i, ((ten p P0 P1 P2 P3').co i : ℝ) * Poly3.ev (mono i) q := by
  simp only [sum10, Ten.co, ten, mono, Matrix.cons_val, Poly3.ev, Poly2.ev, Poly.ev]
  push_cast
  simp only [valQuad_eq h, ev_isQuad h, half, pt, DivTet.phi, DivTet.L_apply, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  push_cast
  ring

lemma J_sixVol (P0 P1 P2 Q3 : ℚ × ℚ × ℚ) :
    J (pt P0) (pt P1) (pt P2) (pt Q3) = (sixVol P0 P1 P2 Q3 : ℝ) := by
  simp only [J, DivTet.det3, cross, sixVol, pt, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

/-- **`intMul` is the integral of the product over the tetrahedron**, when `J > 0`. -/
theorem integral_mul (p r : List (List (List ℚ))) {P0 P1 P2 Q3 : ℚ × ℚ × ℚ}
    (hJ : 0 < J (pt P0) (pt P1) (pt P2) (pt Q3)) :
    ∫ w in tet (pt P0) (pt P1) (pt P2) (pt Q3), Poly3.ev p w * Poly3.ev r w =
      intMul p r P0 P1 P2 Q3 := by
  unfold intMul
  split_ifs with h h2
  · rw [Bool.and_eq_true] at h
    have a : ∀ {p : List (List (List ℚ))}, isLin p = true → ∀ q : P3,
        Poly3.ev p (DivTet.phi (pt P0) (pt P1) (pt P2) (pt Q3) q) =
        valLin p P0 + (q.1 * (valLin p P1 - valLin p P0) +
          (q.2.1 * (valLin p P2 - valLin p P0) + q.2.2 * (valLin p Q3 - valLin p P0))) := by
      intro p hp q
      rw [valLin_eq hp, valLin_eq hp, valLin_eq hp, valLin_eq hp, ev_isLin hp, ev_isLin hp,
        ev_isLin hp, ev_isLin hp, ev_isLin hp, DivTet.phi, DivTet.L_apply]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      ring
    rw [DivTet.integral_tet hJ.ne', abs_of_pos hJ, integral_const_mul]
    simp only [a h.1, a h.2]
    rw [integral_affine, J_sixVol]
    push_cast
    ring
  · rw [Bool.and_eq_true] at h2
    rw [DivTet.integral_tet hJ.ne', abs_of_pos hJ, integral_const_mul]
    simp only [ev_ten h2.1, ev_ten h2.2]
    rw [integral_quad, J_sixVol]
    push_cast
    ring
  · rw [← integral_tet _ hJ]
    simp only [Poly3.ev_mul]

end PolyTet

end Englib
