/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Two
public import Englib.Core.FiniteElement.DivTri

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

/-- The polynomial `q (a + b t)`, as a polynomial in `t`. -/
def compLin (a b : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: q => Poly.add [c] (Poly.mul [a, b] (compLin a b q))

lemma ev_compLin (a b : ℚ) : ∀ (q : List ℚ) (t : ℝ),
    Poly.ev (compLin a b q) t = Poly.ev q (a + b * t)
  | [], t => by simp [compLin, Poly.ev]
  | c :: q, t => by
    simp only [compLin, Poly.ev_add, Poly.ev_mul, ev_compLin a b q t, Poly.ev]
    ring

/-- The polynomial in `t` giving the values of `p` at `P + t (Q − P)`: along the side from `P`
(at `t = 0`) to `Q` (at `t = 1`). -/
def onSide (P Q : ℚ × ℚ) : List (List ℚ) → List ℚ
  | [] => []
  | q :: p => Poly.add (compLin P.2 (Q.2 - P.2) q) (Poly.mul [P.1, Q.1 - P.1] (onSide P Q p))

/-- **`onSide` gives the values of `p` along the side from `P` to `Q`.** -/
theorem ev_onSide (P Q : ℚ × ℚ) : ∀ (p : List (List ℚ)) (t : ℝ),
    Poly.ev (onSide P Q p) t = Poly2.ev p (pt P + t • (pt Q - pt P))
  | [], t => by simp [onSide, Poly.ev, Poly2.ev]
  | q :: p, t => by
    simp only [onSide, Poly.ev_add, Poly.ev_mul, ev_compLin, ev_onSide P Q p t, Poly2.ev, pt,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, Poly.ev]
    push_cast
    ring

/-- Each row integrated in `y`: `∂/∂y (antiY p) = p`. -/
def antiY (p : List (List ℚ)) : List (List ℚ) := p.map Poly.anti

lemma ev_deriv_anti (q : List ℚ) (y : ℝ) : Poly.ev (Poly.deriv (Poly.anti q)) y = Poly.ev q y :=
  (Poly.hasDerivAt_ev (Poly.anti q) y).unique (Poly.hasDerivAt_anti q y)

lemma ev_dy_antiY : ∀ (p : List (List ℚ)) (z : ℝ × ℝ), Poly2.ev (dy (antiY p)) z = Poly2.ev p z
  | [], z => by simp [antiY, dy, Poly2.ev]
  | q :: p, z => by
    have h := ev_dy_antiY p z
    simp only [antiY, dy, List.map_cons, Poly2.ev] at h ⊢
    rw [ev_deriv_anti, h]

/-- The integral over the triangle with corners `P0`, `P1`, `P2` (counterclockwise), computed
with fractions: a sum over the three sides. -/
def intTri (p : List (List ℚ)) (P0 P1 P2 : ℚ × ℚ) : ℚ :=
  -((P1.1 - P0.1) * Poly.integralQ (onSide P0 P1 (antiY p)) 0 1) -
    (P2.1 - P1.1) * Poly.integralQ (onSide P1 P2 (antiY p)) 0 1 -
    (P0.1 - P2.1) * Poly.integralQ (onSide P2 P0 (antiY p)) 0 1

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

end PolyTri

end Englib
