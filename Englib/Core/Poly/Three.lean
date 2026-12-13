/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Two

/-!
# Polynomials in three variables, with exact derivatives and integrals

A polynomial in `x`, `y` and `z` is a list of polynomials in `(y, z)` (`Poly2`), lowest power of
`x` first: `[q₀, q₁, …]` is `q₀(y, z) + x q₁(y, z) + x² q₂(y, z) + …`. A point is
`(x, (y, z)) : ℝ × ℝ × ℝ`. Checkers compute with these exactly. This module proves what the
results mean for real numbers: values, sums, products, the three partial derivatives, values on
a plane `x`, `y` or `z` = constant, and integrals over boxes.

## Main definitions

* `Poly3.ev p (x, y, z)`, `Poly3.add`, `Poly3.smul`, `Poly3.mul`, `Poly3.dx`, `Poly3.dy`,
  `Poly3.dz`.
* `Poly3.atX p a`: the polynomial in `(y, z)` on the plane `x = a`; `Poly3.atY p b` in `(x, z)`
  on `y = b`; `Poly3.atZ p c` in `(x, y)` on `z = c`.
* `Poly3.isZero p`: every coefficient is 0.
* `Poly3.intBox p x₀ x₁ y₀ y₁ z₀ z₁`: the integral over a box, computed with fractions.

## Main statements

* `Poly3.hasFDerivAt_ev`: **the derivative of `p` has the parts `dx p`, `dy p` and `dz p`**.
* `Poly3.integral_box`: **`intBox` is the integral over the box**.

## Summary

- Listed as: `Core.Poly.Three`, `Core.FiniteElement.DivBox`
- Contents: polynomials in three variables; the divergence theorem on a box
- Results: **the flow out of a box equals the integral of the divergence**, also for fields that
  blow up along the box's edges
-/

@[expose] public section

open MeasureTheory Set

namespace Englib

namespace Poly3

open Poly

/-- Value at the point `w = (x, (y, z))`. -/
noncomputable def ev : List (List (List ℚ)) → ℝ × ℝ × ℝ → ℝ
  | [], _ => 0
  | q :: p, w => Poly2.ev q w.2 + w.1 * ev p w

/-- Sum. -/
def add : List (List (List ℚ)) → List (List (List ℚ)) → List (List (List ℚ))
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Poly2.add a b :: add p q

lemma ev_add : ∀ (p q : List (List (List ℚ))) (w : ℝ × ℝ × ℝ), ev (add p q) w = ev p w + ev q w
  | [], q, w => by simp [add, ev]
  | a :: p, [], w => by simp [add, ev]
  | a :: p, b :: q, w => by simp only [add, ev, Poly2.ev_add, ev_add p q w]; ring

/-- A number times a polynomial. -/
def smul (k : ℚ) (p : List (List (List ℚ))) : List (List (List ℚ)) := p.map (Poly2.smul k)

lemma ev_smul (k : ℚ) : ∀ (p : List (List (List ℚ))) (w : ℝ × ℝ × ℝ),
    ev (smul k p) w = k * ev p w
  | [], w => by simp [smul, ev]
  | q :: p, w => by
    have := ev_smul k p w
    simp only [smul, List.map_cons, ev, Poly2.ev_smul] at this ⊢
    rw [this]; ring

/-- A polynomial in `(y, z)` alone times `p`. -/
def mulYZ (q : List (List ℚ)) (p : List (List (List ℚ))) : List (List (List ℚ)) :=
  p.map (Poly2.mul q)

lemma ev_mulYZ (q : List (List ℚ)) : ∀ (p : List (List (List ℚ))) (w : ℝ × ℝ × ℝ),
    ev (mulYZ q p) w = Poly2.ev q w.2 * ev p w
  | [], w => by simp [mulYZ, ev]
  | r :: p, w => by
    have := ev_mulYZ q p w
    simp only [mulYZ, List.map_cons, ev, Poly2.ev_mul] at this ⊢
    rw [this]; ring

/-- Product. -/
def mul : List (List (List ℚ)) → List (List (List ℚ)) → List (List (List ℚ))
  | [], _ => []
  | q :: p, r => add (mulYZ q r) ([] :: mul p r)

lemma ev_mul : ∀ (p r : List (List (List ℚ))) (w : ℝ × ℝ × ℝ), ev (mul p r) w = ev p w * ev r w
  | [], r, w => by simp [mul, ev]
  | q :: p, r, w => by
    simp only [mul, ev_add, ev_mulYZ, ev, Poly2.ev, ev_mul p r w]; ring

/-- Partial derivative in `x`: for `q + x p`, it is `p + x (dx p)`. -/
def dx : List (List (List ℚ)) → List (List (List ℚ))
  | [] => []
  | _ :: p => add p ([] :: dx p)

/-- Partial derivative in `y` (the first variable of each `Poly2` part). -/
def dy (p : List (List (List ℚ))) : List (List (List ℚ)) := p.map Poly2.dx

/-- Partial derivative in `z` (the second variable of each `Poly2` part). -/
def dz (p : List (List (List ℚ))) : List (List (List ℚ)) := p.map Poly2.dy

lemma continuous_ev : ∀ p : List (List (List ℚ)), Continuous (ev p)
  | [] => (continuous_const (y := (0 : ℝ))).congr fun w => by simp [ev]
  | q :: p => by
    have h1 := (Poly2.continuous_ev q).comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
    have h2 := continuous_fst.mul (continuous_ev p)
    exact h1.add h2

/-- The coordinate `x` of a point, as a linear map. -/
noncomputable def ex : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- The coordinate `y` of a point, as a linear map. -/
noncomputable def ey : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The coordinate `z` of a point, as a linear map. -/
noncomputable def ez : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] lemma ex_apply (w : ℝ × ℝ × ℝ) : ex w = w.1 := rfl
@[simp] lemma ey_apply (w : ℝ × ℝ × ℝ) : ey w = w.2.1 := rfl
@[simp] lemma ez_apply (w : ℝ × ℝ × ℝ) : ez w = w.2.2 := rfl

/-- **The derivative of `p` has the parts `dx p`, `dy p` and `dz p`.** -/
theorem hasFDerivAt_ev : ∀ (p : List (List (List ℚ))) (w : ℝ × ℝ × ℝ),
    HasFDerivAt (ev p) (ev (dx p) w • ex + ev (dy p) w • ey + ev (dz p) w • ez) w
  | [], w => by
    simpa [ev, dx, dy, dz] using hasFDerivAt_const (0 : ℝ) w
  | q :: p, w => by
    have hq : HasFDerivAt (fun v : ℝ × ℝ × ℝ => Poly2.ev q v.2)
        (Poly2.ev (Poly2.dx q) w.2 • ey + Poly2.ev (Poly2.dy q) w.2 • ez) w := by
      have := (Poly2.hasFDerivAt_ev q w.2).comp w (hasFDerivAt_snd (p := w))
      refine this.congr_fderiv ?_
      ext <;> simp
    have hp := hasFDerivAt_ev p w
    have hx : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) ex w := hasFDerivAt_fst
    have h := hq.add (hx.mul hp)
    have e : ev (q :: p) = fun v => Poly2.ev q v.2 + v.1 * ev p v := by
      funext v; simp [ev]
    rw [e]
    convert h using 1
    ext <;> simp [dx, dy, dz, ev, ev_add, Poly2.ev]
    ring

/-- The polynomial in `(y, z)` on the plane `x = a`. -/
def atX : List (List (List ℚ)) → ℚ → List (List ℚ)
  | [], _ => []
  | q :: p, a => Poly2.add q (Poly2.smul a (atX p a))

lemma ev_atX : ∀ (p : List (List (List ℚ))) (a : ℚ) (v : ℝ × ℝ),
    Poly2.ev (atX p a) v = ev p ((a : ℝ), v)
  | [], a, v => by simp [atX, ev, Poly2.ev]
  | q :: p, a, v => by
    simp only [atX, Poly2.ev_add, Poly2.ev_smul, ev_atX p a v, ev]

/-- The polynomial in `(x, z)` on the plane `y = b`. -/
def atY (p : List (List (List ℚ))) (b : ℚ) : List (List ℚ) := p.map fun q => Poly2.atX q b

lemma ev_atY : ∀ (p : List (List (List ℚ))) (b : ℚ) (x t : ℝ),
    Poly2.ev (atY p b) (x, t) = ev p (x, ((b : ℝ), t))
  | [], b, x, t => by simp [atY, ev, Poly2.ev]
  | q :: p, b, x, t => by
    have := ev_atY p b x t
    simp only [atY, List.map_cons, Poly2.ev, Poly2.ev_atX, ev] at this ⊢
    rw [this]

/-- The polynomial in `(x, y)` on the plane `z = c`. -/
def atZ (p : List (List (List ℚ))) (c : ℚ) : List (List ℚ) := p.map fun q => Poly2.atY q c

lemma ev_atZ : ∀ (p : List (List (List ℚ))) (c : ℚ) (x t : ℝ),
    Poly2.ev (atZ p c) (x, t) = ev p (x, (t, (c : ℝ)))
  | [], c, x, t => by simp [atZ, ev, Poly2.ev]
  | q :: p, c, x, t => by
    have := ev_atZ p c x t
    simp only [atZ, List.map_cons, Poly2.ev, Poly2.ev_atY, ev] at this ⊢
    rw [this]

/-- Every coefficient is 0. -/
def isZero (p : List (List (List ℚ))) : Bool := p.all Poly2.isZero

lemma ev_eq_zero_of_isZero : ∀ (p : List (List (List ℚ))), isZero p = true → ∀ w, ev p w = 0
  | [], _, w => by simp [ev]
  | q :: p, h, w => by
    simp only [isZero, List.all_cons, Bool.and_eq_true] at h
    simp [ev, Poly2.ev_eq_zero_of_isZero q h.1, ev_eq_zero_of_isZero p h.2 w]

/-- The integral over the rectangle `[y₀, y₁] × [z₀, z₁]` of each part: a polynomial in `x`. -/
def sliceInts (p : List (List (List ℚ))) (y₀ y₁ z₀ z₁ : ℚ) : List ℚ :=
  p.map fun q => Poly2.intRect q y₀ y₁ z₀ z₁

lemma integral_yz : ∀ (p : List (List (List ℚ))) {y₀ y₁ z₀ z₁ : ℚ} (_ : y₀ ≤ y₁)
    (_ : z₀ ≤ z₁) (x : ℝ),
    ∫ v in Icc ((y₀ : ℝ), (z₀ : ℝ)) ((y₁ : ℝ), (z₁ : ℝ)), ev p (x, v) =
      Poly.ev (sliceInts p y₀ y₁ z₀ z₁) x
  | [], _, _, _, _, _, _, x => by simp [ev, sliceInts, Poly.ev]
  | q :: p, y₀, y₁, z₀, z₁, hy, hz, x => by
    simp only [ev, sliceInts, List.map_cons, Poly.ev]
    have hc : Continuous fun v : ℝ × ℝ => x * ev p (x, v) :=
      continuous_const.mul ((continuous_ev p).comp (continuous_const.prodMk continuous_id))
    rw [integral_add ((Poly2.continuous_ev q).continuousOn.integrableOn_compact isCompact_Icc)
      (hc.continuousOn.integrableOn_compact isCompact_Icc), integral_const_mul,
      Poly2.integral_rect q hy hz]
    have := integral_yz p hy hz x
    simp only [sliceInts] at this
    rw [this]

/-- The integral over the box `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]`, computed with fractions. -/
def intBox (p : List (List (List ℚ))) (x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) : ℚ :=
  integralQ (sliceInts p y₀ y₁ z₀ z₁) x₀ x₁

/-- **`intBox` is the integral over the box** (for `x₀ ≤ x₁`, `y₀ ≤ y₁`, `z₀ ≤ z₁`). -/
theorem integral_box (p : List (List (List ℚ))) {x₀ x₁ y₀ y₁ z₀ z₁ : ℚ} (hx : x₀ ≤ x₁)
    (hy : y₀ ≤ y₁) (hz : z₀ ≤ z₁) :
    ∫ w in Icc ((x₀ : ℝ), ((y₀ : ℝ), (z₀ : ℝ))) ((x₁ : ℝ), ((y₁ : ℝ), (z₁ : ℝ))), ev p w =
      intBox p x₀ x₁ y₀ y₁ z₀ z₁ := by
  have hx' : (x₀ : ℝ) ≤ x₁ := by exact_mod_cast hx
  have hint : IntegrableOn (ev p)
      (Icc (x₀ : ℝ) x₁ ×ˢ Icc ((y₀ : ℝ), (z₀ : ℝ)) ((y₁ : ℝ), (z₁ : ℝ))) :=
    (continuous_ev p).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← Icc_prod_Icc]
  refine (setIntegral_prod _ hint).trans ?_
  simp only [intBox, cast_integralQ]
  rw [intervalIntegral.integral_of_le hx', setIntegral_congr_set (Ioc_ae_eq_Icc).symm]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  exact integral_yz p hy hz x

end Poly3

end Englib
