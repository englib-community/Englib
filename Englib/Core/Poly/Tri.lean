/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Tri.Defs
public import Englib.Core.Poly.Two
public import Englib.Core.FiniteElement.DivTri
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polynomials on triangles: values along a side and exact integrals

Checkers on triangle meshes need two things, computed exactly with fractions:
* the values of a polynomial in `x` and `y` along one side of a triangle, as a polynomial in
  the position `t` along the side (`t = 0` at the first corner, `t = 1` at the second);
* the integral of a polynomial over a triangle.

The integral comes from the divergence theorem on a triangle (`DivTri.integral_div_tri`): take
`G` with `∂G/∂y = p` (integrate each row in `y`); then the integral of `p` over the triangle is
a sum of three integrals along the sides, which are integrals of polynomials in one variable.

## Main definitions

* `PolyTri.pt P`: the point with rational coordinates `P`, as a real point.
* `PolyTri.onSide p P Q`: the polynomial in `t` giving `p` at `P + t (Q − P)`.
* `PolyTri.intTri p P0 P1 P2`: the integral over the triangle, computed with fractions.

## Main statements

* `PolyTri.ev_onSide`: `onSide` gives the values of `p` along the side.
* `PolyTri.integral_tri`: **`intTri` is the integral over the triangle**, when the corners go
  counterclockwise.

## Summary

- Contents: polynomials on triangles
- Results: values along a side, and **the exact integral over a triangle**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace PolyTri

open Poly2 DivTri

/-- The point with rational coordinates `P`, as a real point. -/
def pt (P : ℚ × ℚ) : ℝ × ℝ := ((P.1 : ℝ), (P.2 : ℝ))

lemma ev_compLin (a b : ℚ) : ∀ (q : List ℚ) (t : ℝ),
    Poly.ev (compLin a b q) t = Poly.ev q (a + b * t)
  | [], t => by simp [compLin, Poly.ev]
  | c :: q, t => by
    simp only [compLin, Poly.ev_add, Poly.ev_mul, ev_compLin a b q t, Poly.ev]
    ring

/-- **`onSide` gives the values of `p` along the side from `P` to `Q`.** -/
theorem ev_onSide (P Q : ℚ × ℚ) : ∀ (p : List (List ℚ)) (t : ℝ),
    Poly.ev (onSide P Q p) t = Poly2.ev p (pt P + t • (pt Q - pt P))
  | [], t => by simp [onSide, Poly.ev, Poly2.ev]
  | q :: p, t => by
    simp only [onSide, Poly.ev_add, Poly.ev_mul, ev_compLin, ev_onSide P Q p t, Poly2.ev, pt,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, Poly.ev]
    push_cast
    ring_nf

lemma ev_deriv_anti (q : List ℚ) (y : ℝ) : Poly.ev (Poly.deriv (Poly.anti q)) y = Poly.ev q y :=
  (Poly.hasDerivAt_ev (Poly.anti q) y).unique (Poly.hasDerivAt_anti q y)

lemma ev_dy_antiY : ∀ (p : List (List ℚ)) (z : ℝ × ℝ), Poly2.ev (dy (antiY p)) z = Poly2.ev p z
  | [], z => by simp [antiY, dy, Poly2.ev]
  | q :: p, z => by
    have h := ev_dy_antiY p z
    simp only [antiY, dy, List.map_cons, Poly2.ev] at h ⊢
    rw [ev_deriv_anti, h]

lemma tri_compact (P0 P1 P2 : ℝ × ℝ) : IsCompact (tri P0 P1 P2) :=
  T0_compact.image (phi_cont P0 P1 P2)

lemma side_zero (G : ℝ × ℝ → ℝ) (P Q : ℚ × ℚ) :
    side (fun _ => 0) G (pt P) (pt Q) =
      -((Q.1 - P.1 : ℚ) : ℝ) * ∫ t in (0 : ℝ)..1, G (pt P + t • (pt Q - pt P)) := by
  rw [side, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [pt]
  push_cast
  ring

/-- **`intTri` is the integral over the triangle**, when its corners go counterclockwise. -/
theorem integral_tri (p : List (List ℚ)) {P0 P1 P2 : ℚ × ℚ} (hJ : 0 < J (pt P0) (pt P1) (pt P2)) :
    ∫ z in tri (pt P0) (pt P1) (pt P2), Poly2.ev p z = intTri p P0 P1 P2 := by
  set A := antiY p
  have hK := tri_compact (pt P0) (pt P1) (pt P2)
  have cA := Poly2.continuous_ev A
  have h := integral_div_tri hJ (F := fun _ => 0) (G := Poly2.ev A) (F' := fun _ => 0)
    (G' := fun z => Poly2.ev (dx A) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Poly2.ev (dy A) z • ContinuousLinearMap.snd ℝ ℝ ℝ)
    continuousOn_const cA.continuousOn (fun z _ => hasFDerivAt_const 0 z)
    (fun z _ => hasFDerivAt_ev A z) (integrableOn_zero) (integrableOn_zero)
    (by
      refine (ContinuousOn.integrableOn_compact hK ?_)
      simpa using (Poly2.continuous_ev (dx A)).continuousOn)
    (by
      refine (ContinuousOn.integrableOn_compact hK ?_)
      simpa using (Poly2.continuous_ev (dy A)).continuousOn)
  have hA : ∀ z, Poly2.ev (dy A) z = Poly2.ev p z := ev_dy_antiY p
  simp only [zero_apply, zero_add, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, hA] at h
  rw [h, side_zero _ _ _, side_zero _ _ _, side_zero _ _ _, intTri]
  simp only [Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Poly.cast_integralQ, Rat.cast_zero,
    Rat.cast_one, ev_onSide]
  ring

/-! ### The integral with integers -/

/-- Value of a polynomial with integer coefficients. -/
noncomputable def evZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => c + x * evZ p x

/-- Value of a polynomial in `x` and `y` with integer coefficients. -/
noncomputable def evZ2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | q :: p, x, y => evZ q y + x * evZ2 p x y

lemma continuous_evZ : ∀ p : List ℤ, Continuous (evZ p)
  | [] => continuous_const
  | _ :: p => continuous_const.add (continuous_id.mul (continuous_evZ p))

lemma evZ_addZ : ∀ (p q : List ℤ) (t : ℝ), evZ (addZ p q) t = evZ p t + evZ q t
  | [], q, t => by simp [addZ, evZ]
  | a :: p, [], t => by simp [addZ, evZ]
  | a :: p, b :: q, t => by
    simp only [addZ, evZ, evZ_addZ p q t]
    push_cast
    ring

lemma evZ_mulLinZ (a b : ℤ) : ∀ (q : List ℤ) (r : ℤ) (t : ℝ),
    evZ (mulLinZ a b r q) t = b * r + (a + b * t) * evZ q t
  | [], r, t => by simp [mulLinZ, evZ]
  | c :: q, r, t => by
    simp only [mulLinZ, evZ, evZ_mulLinZ a b q c t]
    push_cast
    ring

lemma evZ_compLinZ (a b : ℤ) : ∀ (q : List ℤ) (t : ℝ),
    evZ (compLinZ a b q) t = evZ q (a + b * t)
  | [], t => by simp [compLinZ, evZ]
  | c :: q, t => by
    simp only [compLinZ, evZ_addZ, evZ_mulLinZ, evZ_compLinZ a b q t, evZ]
    push_cast
    ring

lemma evZ_onSideZ (a b u v : ℤ) : ∀ (p : List (List ℤ)) (t : ℝ),
    evZ (onSideZ a b u v p) t = evZ2 p (a + u * t) (b + v * t)
  | [], t => by simp [onSideZ, evZ, evZ2]
  | q :: p, t => by
    simp only [onSideZ, evZ_addZ, evZ_mulLinZ, evZ_compLinZ, evZ_onSideZ a b u v p t, evZ2]
    push_cast
    ring

/-- A division of natural numbers that is exact, in `ℝ`. -/
lemma cast_div_of_mod {K n : ℕ} (h : K % n = 0) (hn : (n : ℝ) ≠ 0) :
    ((K / n : ℕ) : ℝ) = K / n :=
  Nat.cast_div (Nat.dvd_of_mod_eq_zero h) hn

lemma evZ_rowZ (K d e : ℕ) (y : ℝ) : ∀ (q : List ℚ) (j : ℕ), rowOk K e j q = true →
    evZ (rowZ K d e j q) (d * y) * (d : ℝ) ^ (j + 1) =
      K * (d : ℝ) ^ e * Poly.ev (Poly.antiAux j q) y
  | [], j, _ => by simp [rowZ, evZ, Poly.antiAux, Poly.ev]
  | c :: q, j, h => by
    simp only [rowOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have ih := evZ_rowZ K d e y q (j + 1) h.2
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hc : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_nz
    have hdiv := cast_div_of_mod h.1.1 (by push_cast; exact mul_ne_zero hc hj)
    have hpow : (d : ℝ) ^ (e - (j + 1)) * (d : ℝ) ^ (j + 1) = (d : ℝ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel h.1.2]
    have hval : (c : ℝ) = c.num / c.den := Rat.cast_def c
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hdiv
    simp only [rowZ, evZ, Poly.antiAux, Poly.ev, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_pow, hdiv]
    push_cast
    have e1 : ((c.num : ℝ) * (K / (c.den * (j + 1)) * (d : ℝ) ^ (e - (j + 1))) +
        d * y * evZ (rowZ K d e (j + 1) q) (d * y)) * (d : ℝ) ^ (j + 1) =
        c.num * (K / (c.den * (j + 1))) * ((d : ℝ) ^ (e - (j + 1)) * (d : ℝ) ^ (j + 1)) +
        y * (evZ (rowZ K d e (j + 1) q) (d * y) * (d : ℝ) ^ (j + 1 + 1)) := by ring
    rw [e1, hpow, ih, hval]
    field_simp

lemma evZ2_rowsZ (K d : ℕ) (hd : (d : ℝ) ≠ 0) (x y : ℝ) : ∀ (p : List (List ℚ)) (e : ℕ),
    rowsOk K e p = true →
      evZ2 (rowsZ K d e p) (d * x) (d * y) = K * (d : ℝ) ^ e * Poly2.ev (antiY p) (x, y)
  | [], e, _ => by simp [rowsZ, evZ2, antiY, Poly2.ev]
  | q :: p, e, h => by
    simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := evZ2_rowsZ K d hd x y p (e - 1) h.2
    have hr := evZ_rowZ K d e y q 0 h.1.2
    have hpow : (d : ℝ) ^ e = d * (d : ℝ) ^ (e - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h.1.1]
    simp only [rowsZ, evZ2, evZ, ih]
    simp only [antiY, List.map_cons, Poly2.ev, Poly.anti, Poly.ev, zero_add, pow_one] at hr ⊢
    push_cast
    rw [zero_add, zero_add]
    have e2 : (d : ℝ) * y * evZ (rowZ K d e 0 q) (d * y) =
        y * (evZ (rowZ K d e 0 q) (d * y) * d) := by ring
    rw [e2, hr, hpow]
    ring

lemma intZ_eq (L : ℕ) (hL : (L : ℝ) ≠ 0) : ∀ (q : List ℤ) (m : ℕ), intOk L m q = true →
    (intZ L m q : ℝ) = L * ∫ t in (0 : ℝ)..1, t ^ m * evZ q t
  | [], m, _ => by simp [intZ, evZ]
  | b :: q, m, h => by
    simp only [intOk, Bool.and_eq_true, beq_iff_eq] at h
    have ih := intZ_eq L hL q (m + 1) h.2
    have hdiv := cast_div_of_mod h.1 (by positivity)
    have split : ∀ t : ℝ, t ^ m * evZ (b :: q) t = b * t ^ m + t ^ (m + 1) * evZ q t := by
      intro t
      simp only [evZ]
      ring
    simp only [split]
    have i1 : IntervalIntegrable (fun t : ℝ => (b : ℝ) * t ^ m) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => (b : ℝ) * t ^ m).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => t ^ (m + 1) * evZ q t) MeasureTheory.volume 0 1 :=
      ((continuous_pow (m + 1)).mul (continuous_evZ q)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, integral_pow]
    rw [Nat.cast_add, Nat.cast_one] at hdiv
    simp only [intZ, Int.cast_add, Int.cast_mul, Int.cast_natCast, hdiv, ih, one_pow]
    rw [zero_pow (Nat.succ_ne_zero m)]
    ring

lemma cast_timesZ {d : ℕ} {x : ℚ} (h : d % x.den = 0) : (timesZ d x : ℝ) = d * (x : ℝ) := by
  have hx : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  have hdiv := cast_div_of_mod h hx
  rw [timesZ, Int.cast_mul, Int.cast_natCast, hdiv, Rat.cast_def x]
  ring

/-- One side of `intTriZ`: `K dᴺ L` times the integral along the side. -/
lemma intZ_side {K d N L : ℕ} (hd : (d : ℝ) ≠ 0) (hL : (L : ℝ) ≠ 0) {p : List (List ℚ)}
    (hp : rowsOk K N p = true) {P Q : ℚ × ℚ} {a b a' b' : ℤ} (ha : (a : ℝ) = d * (P.1 : ℝ))
    (hb : (b : ℝ) = d * (P.2 : ℝ)) (ha' : (a' : ℝ) = d * (Q.1 : ℝ))
    (hb' : (b' : ℝ) = d * (Q.2 : ℝ))
    (h : intOk L 0 (onSideZ a b (a' - a) (b' - b) (rowsZ K d N p)) = true) :
    (intZ L 0 (onSideZ a b (a' - a) (b' - b) (rowsZ K d N p)) : ℝ) =
      K * (d : ℝ) ^ N * L * (Poly.integralQ (onSide P Q (antiY p)) 0 1 : ℚ) := by
  rw [intZ_eq L hL _ 0 h, Poly.cast_integralQ]
  have e : ∀ t : ℝ, t ^ 0 * evZ (onSideZ a b (a' - a) (b' - b) (rowsZ K d N p)) t =
      K * (d : ℝ) ^ N * Poly.ev (onSide P Q (antiY p)) t := by
    intro t
    rw [pow_zero, one_mul, evZ_onSideZ, ev_onSide]
    push_cast
    rw [ha, hb, ha', hb']
    have e1 : (d : ℝ) * (P.1 : ℝ) + (d * (Q.1 : ℝ) - d * (P.1 : ℝ)) * t =
        d * ((P.1 : ℝ) + t * ((Q.1 : ℝ) - (P.1 : ℝ))) := by ring
    have e2 : (d : ℝ) * (P.2 : ℝ) + (d * (Q.2 : ℝ) - d * (P.2 : ℝ)) * t =
        d * ((P.2 : ℝ) + t * ((Q.2 : ℝ) - (P.2 : ℝ))) := by ring
    rw [e1, e2, evZ2_rowsZ K d hd _ _ p N hp]
    rfl
  simp only [e, intervalIntegral.integral_const_mul, Rat.cast_zero, Rat.cast_one]
  ring

/-- **The integral with integers is the integral with fractions.** -/
theorem intTriZ_eq (p : List (List ℚ)) (P0 P1 P2 : ℚ × ℚ) :
    intTriZ p P0 P1 P2 = intTri p P0 P1 P2 := by
  unfold intTriZ
  extract_lets d N L K A x0 y0 x1 y1 x2 y2 s0 s1 s2
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, hK⟩, hL⟩, hp⟩, h1, h2, h3, h4, h5, h6⟩, i0⟩, i1⟩, i2⟩ := h
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have c1 : (x0 : ℝ) = d * (P0.1 : ℝ) := cast_timesZ h1
    have c2 : (y0 : ℝ) = d * (P0.2 : ℝ) := cast_timesZ h2
    have c3 : (x1 : ℝ) = d * (P1.1 : ℝ) := cast_timesZ h3
    have c4 : (y1 : ℝ) = d * (P1.2 : ℝ) := cast_timesZ h4
    have c5 : (x2 : ℝ) = d * (P2.1 : ℝ) := cast_timesZ h5
    have c6 : (y2 : ℝ) = d * (P2.2 : ℝ) := cast_timesZ h6
    have r0 := intZ_side (P := P0) (Q := P1) hd' hL' hp c1 c2 c3 c4 i0
    have r1 := intZ_side (P := P1) (Q := P2) hd' hL' hp c3 c4 c5 c6 i1
    have r2 := intZ_side (P := P2) (Q := P0) hd' hL' hp c5 c6 c1 c2 i2
    change (intZ L 0 s0 : ℝ) = _ at r0
    change (intZ L 0 s1 : ℝ) = _ at r1
    change (intZ L 0 s2 : ℝ) = _ at r2
    apply Rat.cast_injective (α := ℝ)
    rw [intTri]
    push_cast
    rw [r0, r1, r2, c1, c3, c5]
    field_simp
  · rfl

end PolyTri

end Englib
