/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Observed order of accuracy

A numerical scheme of formal order `p` has a discretization error that falls like `hᵖ` when the
mesh is refined. Code verification compares the order observed on two meshes, with spacings `rh`
and `h` (`r > 1`) and errors `e_c` and `e_f` against an exact solution, with the formal order:

  `p̂ = ln (e_c / e_f) / ln r`

(Oberkampf and Roy, *Verification and Validation in Scientific Computing*, Cambridge University
Press, 2010, Section 5.3.2, Eqs. (5.22) and (5.23)). The observed order is irrational in
general, but a bound on it is a comparison of fractions: `m / q ≤ p̂` exactly when
`r ^ m ≤ (e_c / e_f) ^ q`, for whole numbers `m` and `q > 0`. A checker compares exact
fractions and needs no logarithm.

## Main definitions

* `Verification.observedOrder r ec ef`: `ln (ec / ef) / ln r`, over the reals.

## Main statements

* `Verification.le_observedOrder_iff`: **`m / q ≤ p̂ ↔ r ^ m ≤ (ec / ef) ^ q`**.
* `Verification.observedOrder_le_iff`: **`p̂ ≤ m / q ↔ (ec / ef) ^ q ≤ r ^ m`**.
* `Verification.observedOrder_of_power`: when the error is exactly `g hᵖ` on both meshes, the
  observed order is `p` (the formula is right in the asymptotic range).

## Implementation notes

The statements are about the numbers given: that they are the errors of the code against an
exact solution of the same mathematical model, that the meshes are refined systematically and
that round-off and iterative errors are small (at most 1% of the discretization error,
Oberkampf and Roy, Section 5.3.2.2) is evidence the checker does not have. A match on two
meshes does not show that they are in the asymptotic range: Section 5.5.1 (step 5) recommends
at least four meshes.

## Tags

code verification, order of accuracy, mesh refinement, method of manufactured solutions

## Summary

- Contents: observed order of accuracy from two meshes
- Results: **a bound on the observed order is an exact comparison of fractions**
-/

@[expose] public section

namespace Englib

namespace Verification

/-- The observed order of accuracy `ln (ec / ef) / ln r` of errors `ec` on the coarse mesh and
`ef` on the fine one, refined by the factor `r` (Oberkampf and Roy 2010, Eq. (5.22)). Over the
reals; meaningful for `r > 1` and positive errors. -/
noncomputable def observedOrder (r ec ef : ℝ) : ℝ := Real.log (ec / ef) / Real.log r

/-- **A lower bound on the observed order is a comparison of fractions**: for `r > 1`,
positive errors, a whole number `m` and `q > 0`, `m / q ≤ p̂` exactly when
`r ^ m ≤ (ec / ef) ^ q`. -/
theorem le_observedOrder_iff {r ec ef : ℝ} (hr : 1 < r) (hc : 0 < ec) (hf : 0 < ef) (m : ℤ)
    {q : ℕ} (hq : 0 < q) :
    (m / q : ℝ) ≤ observedOrder r ec ef ↔ r ^ m ≤ (ec / ef) ^ q := by
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : 0 < ec / ef := div_pos hc hf
  unfold observedOrder
  rw [div_le_div_iff₀ hq' hlr, ← Real.log_le_log_iff (zpow_pos (by linarith) m)
    (pow_pos hratio q), Real.log_zpow, Real.log_pow]
  constructor <;> intro h <;> linarith

/-- **An upper bound on the observed order is a comparison of fractions**: `p̂ ≤ m / q` exactly
when `(ec / ef) ^ q ≤ r ^ m`. -/
theorem observedOrder_le_iff {r ec ef : ℝ} (hr : 1 < r) (hc : 0 < ec) (hf : 0 < ef) (m : ℤ)
    {q : ℕ} (hq : 0 < q) :
    observedOrder r ec ef ≤ (m / q : ℝ) ↔ (ec / ef) ^ q ≤ r ^ m := by
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : 0 < ec / ef := div_pos hc hf
  unfold observedOrder
  rw [div_le_div_iff₀ hlr hq', ← Real.log_le_log_iff (pow_pos hratio q)
    (zpow_pos (by linarith) m), Real.log_zpow, Real.log_pow]
  constructor <;> intro h <;> linarith

/-- **In the asymptotic range the formula gives the order**: if the errors are exactly `g (r h)ᵖ`
and `g hᵖ` (`g, h > 0`, `r > 1`), the observed order is `p`. -/
theorem observedOrder_of_power {r g h p : ℝ} (hr : 1 < r) (hg : 0 < g) (hh : 0 < h) :
    observedOrder r (g * (r * h) ^ p) (g * h ^ p) = p := by
  have hr0 : 0 < r := by linarith
  have hlr : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  unfold observedOrder
  have hhp : 0 < h ^ p := Real.rpow_pos_of_pos hh p
  rw [Real.mul_rpow hr0.le hh.le, show g * (r ^ p * h ^ p) / (g * h ^ p) = r ^ p by
    field_simp, Real.log_rpow hr0]
  field_simp

end Verification

end Englib
