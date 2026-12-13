/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Head-loss laws of pipes, named and versioned

Water loses head (energy per weight) as it flows along a pipe. The usual laws all have the form

  `h = r · Q · |Q| ^ e`, that is `|h| = r |Q| ^ m` with flow exponent `m = 1 + e`,

where `Q` is the flow (its sign gives the direction), `r > 0` the pipe's resistance and `h` the
head lost from the upstream end to the downstream end. The loss always has the sign of the flow.

A law is data: a name, a version, and the exponent `e = p / q` as a fraction. A released law
never changes; a corrected law gets a new version.

## Main definitions

* `HeadLossLaw`: a named, versioned law.
* `HeadLossLaw.quadraticV1`: flow exponent 2 (Darcy–Weisbach with a fixed friction factor,
  and Chezy–Manning).
* `HeadLossLaw.hazenWilliamsV1`: flow exponent 1.852 (Hazen–Williams).
* `HeadLossLaw.loss`: the head lost, `r · Q · |Q| ^ e`, over `ℝ`.

## Main statements

* `HeadLossLaw.le_rpow_of_pow_le`, `HeadLossLaw.rpow_le_of_le_pow`: a fraction is below (above)
  `x ^ (p / q)` when its `q`-th power is below (above) `x ^ p`: exact checks with whole powers.
* `HeadLossLaw.energy_of_brackets`: if the head drop is within `tol` of the loss computed with a
  low and a high value of `|Q| ^ e`, it is within `tol` of the true loss.
* `HeadLossLaw.flow_mul_loss_nonneg`: the loss never gives energy back (`Q · h ≥ 0`).
* `HeadLossLaw.drop_pos`: a head drop within `tol` of a loss larger than `tol` is positive.

## Sources

The flow exponents come from the US EPA, *Draft EPANET 2.2 Users Manual* (August 2019),
section 3.1, "Pipes", Table 3.1 "Pipe Headloss Formulas for Full Flow": Hazen–Williams 1.852,
Darcy–Weisbach 2, Chezy–Manning 2, with `h_L = A q^B`. The resistance `r` (the manual's `A`)
comes from the pipe's length, diameter and roughness; it is an input here. In Darcy–Weisbach
the friction factor depends on the flow; `quadraticV1` takes it fixed (fully rough pipes, or a
value checked separately).

## Tags

hydraulics, pipe, head loss, Hazen–Williams, Darcy–Weisbach, Manning, law

## Summary

- Contents: head-loss laws by name and version: quadratic, Hazen–Williams (`r Q \|Q\|^0.852`)
- Results: **the head drop is within the tolerance of the true loss**, checked with fractions on
  each side of the power; the loss never gives energy back

## Field

ANZSRC 2020 `400513`
-/

@[expose] public section

namespace Englib

/-- A head-loss law `h = r · Q · |Q| ^ (p / q)`: a name, a version and the exponent as a
fraction. The flow exponent is `1 + p / q`. -/
structure HeadLossLaw where
  /-- The law's name, such as `"hazen-williams"`. -/
  name : String
  /-- Its version; a released version never changes. -/
  version : ℕ
  /-- Numerator of the exponent of `|Q|`. -/
  p : ℕ
  /-- Denominator of the exponent of `|Q|`. -/
  q : ℕ
  /-- The denominator is not zero. -/
  q_pos : 0 < q
  deriving Repr

namespace HeadLossLaw

/-- Flow exponent 2: Darcy–Weisbach with a fixed friction factor, and Chezy–Manning (EPANET 2.2
Users Manual, Table 3.1). -/
def quadraticV1 : HeadLossLaw := ⟨"quadratic", 1, 1, 1, by norm_num⟩

/-- Flow exponent 1.852: Hazen–Williams (EPANET 2.2 Users Manual, Table 3.1). So `|Q|` is raised
to `0.852 = 213 / 250`. -/
def hazenWilliamsV1 : HeadLossLaw := ⟨"hazen-williams", 1, 213, 250, by norm_num⟩

/-- The laws Englib knows, by name and version. -/
def known : List HeadLossLaw := [quadraticV1, hazenWilliamsV1]

/-- The exponent of `|Q|`, `p / q`. -/
noncomputable def e (L : HeadLossLaw) : ℝ := (L.p : ℝ) / L.q

/-- **The head lost** in a pipe of resistance `r` carrying the flow `Q`: `r · Q · |Q| ^ e`. -/
noncomputable def loss (L : HeadLossLaw) (r Q : ℝ) : ℝ := r * Q * |Q| ^ L.e

/-- For the quadratic law, the loss is `r Q |Q|`. -/
theorem loss_quadratic (r Q : ℝ) : quadraticV1.loss r Q = r * Q * |Q| := by
  simp [loss, e, quadraticV1]

/-- `x ^ (p / q)` as the `q`-th root of `x ^ p`. -/
theorem rpow_div_eq {x : ℝ} (hx : 0 ≤ x) (p q : ℕ) :
    x ^ ((p : ℝ) / q) = (x ^ p) ^ ((q : ℝ)⁻¹) := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]

/-- **A fraction below the power**: if `lo ^ q ≤ x ^ p` then `lo ≤ x ^ (p / q)`. -/
theorem le_rpow_of_pow_le {x lo : ℝ} {p q : ℕ} (hq : 0 < q) (hx : 0 ≤ x) (hlo : 0 ≤ lo)
    (h : lo ^ q ≤ x ^ p) : lo ≤ x ^ ((p : ℝ) / q) := by
  rw [rpow_div_eq hx, ← Real.pow_rpow_inv_natCast hlo hq.ne' ]
  exact Real.rpow_le_rpow (pow_nonneg hlo q) h (by positivity)

/-- **A fraction above the power**: if `x ^ p ≤ hi ^ q` then `x ^ (p / q) ≤ hi`. -/
theorem rpow_le_of_le_pow {x hi : ℝ} {p q : ℕ} (hq : 0 < q) (hx : 0 ≤ x) (hhi : 0 ≤ hi)
    (h : x ^ p ≤ hi ^ q) : x ^ ((p : ℝ) / q) ≤ hi := by
  rw [rpow_div_eq hx, ← Real.pow_rpow_inv_natCast hhi hq.ne']
  exact Real.rpow_le_rpow (pow_nonneg hx p) h (by positivity)

/-- **The energy check from two brackets.** If `lo ≤ |Q| ^ e ≤ hi` and the head drop
`d` is within `tol` of both `r Q lo` and `r Q hi`, then it is within `tol` of the true loss. -/
theorem energy_of_brackets (L : HeadLossLaw) {r Q d lo hi tol : ℝ}
    (hlo : lo ≤ |Q| ^ L.e) (hhi : |Q| ^ L.e ≤ hi) (h1 : |d - r * Q * lo| ≤ tol)
    (h2 : |d - r * Q * hi| ≤ tol) : |d - L.loss r Q| ≤ tol := by
  unfold loss
  rw [abs_le] at h1 h2 ⊢
  rcases le_total 0 (r * Q) with hs | hs
  · have a := mul_le_mul_of_nonneg_left hlo hs
    have b := mul_le_mul_of_nonneg_left hhi hs
    constructor <;> nlinarith
  · have a := mul_le_mul_of_nonpos_left hlo hs
    have b := mul_le_mul_of_nonpos_left hhi hs
    constructor <;> nlinarith

/-- **The loss never gives energy back**: `Q · h = r Q² |Q| ^ e ≥ 0`. -/
theorem flow_mul_loss_nonneg (L : HeadLossLaw) {r : ℝ} (hr : 0 ≤ r) (Q : ℝ) :
    0 ≤ Q * L.loss r Q := by
  unfold loss
  have : 0 ≤ |Q| ^ L.e := Real.rpow_nonneg (abs_nonneg Q) _
  have h : Q * (r * Q * |Q| ^ L.e) = r * (Q * Q) * |Q| ^ L.e := by ring
  rw [h]; exact mul_nonneg (mul_nonneg hr (mul_self_nonneg Q)) this

/-- **Dissipation in one pipe**: `Q · d ≥ Q · h − tol |Q|` when `|d − h| ≤ tol`. -/
theorem flow_mul_drop_ge (L : HeadLossLaw) {r Q d tol : ℝ} (h : |d - L.loss r Q| ≤ tol) :
    Q * L.loss r Q - tol * |Q| ≤ Q * d := by
  have h1 : |Q * (d - L.loss r Q)| ≤ tol * |Q| := by
    rw [abs_mul, mul_comm tol]; exact mul_le_mul_of_nonneg_left h (abs_nonneg Q)
  have := neg_abs_le (Q * (d - L.loss r Q))
  nlinarith

/-- **Certified flow direction**: if the loss is more than `tol`, the head drops (`d > 0`). -/
theorem drop_pos (L : HeadLossLaw) {r Q d tol : ℝ} (h : |d - L.loss r Q| ≤ tol)
    (hbig : tol < L.loss r Q) : 0 < d := by
  have := (abs_le.1 h).1
  linarith

/-- For a positive flow and a positive resistance, the loss is positive. -/
theorem loss_pos (L : HeadLossLaw) {r Q : ℝ} (hr : 0 < r) (hQ : 0 < Q) : 0 < L.loss r Q := by
  unfold loss
  exact mul_pos (mul_pos hr hQ) (Real.rpow_pos_of_pos (abs_pos.2 hQ.ne') _)

end HeadLossLaw

end Englib
