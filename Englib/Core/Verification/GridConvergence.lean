/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Verification.Order

/-!
# Grid convergence index (solution verification)

When the exact solution is unknown, the discretization error of a result is estimated from the
same quantity computed on three systematically refined meshes: `f₁` (fine), `f₂`, `f₃` (coarse),
refined by a constant factor `r > 1`. With `R = (f₃ − f₂) / (f₂ − f₁)`, the observed order is
`p̂ = ln R / ln r` (Oberkampf and Roy, *Verification and Validation in Scientific Computing*,
Cambridge University Press, 2010, Section 8.4.2.1, Eq. (8.70)), and Roache's grid convergence
index turns the difference of the two finest results into an uncertainty in the fine result:

  `GCI = F_s / (r^p − 1) · |f₂ − f₁|`  (Eq. (8.78)).

The factor of safety `F_s` and the order `p` follow the rule of Table 8.1 (Section 8.6.2): if
`|p̂ − p_f| / p_f ≤ 0.1`, with `p_f` the formal order, then `F_s = 1.25` and `p = p_f`;
otherwise `F_s = 3` and `p = min (max (0.5, p̂), p_f)`. With two meshes only, `F_s = 3` and
`p = p_f` (Section 8.6.2, after Roache 1998). The rule is the one of that book, edition 2010; a
different rule is a different version.

Every case is decided with fractions: the agreement test is `r ^ (9 p_f) ≤ R¹⁰ ≤ r ^ (11 p_f)`,
`r ^ p̂ = R` exactly, and when `p = 1/2`, `U ≥ F_s |f₂ − f₁| / (√r − 1)` is
`(U + F_s |f₂ − f₁|)² ≤ U² r` for `U ≥ 0`.

## Main definitions

* `GridConvergence.fsAsymptotic`, `fsOther`, `agreement`, `minOrder`: the constants of Table 8.1.
* `GridConvergence.table81`: the factor of safety and the order of Table 8.1, over the reals.
* `GridConvergence.gci`: Eq. (8.78).
* `GridConvergence.Check`, `GridConvergence.TwoCheck`: decidable checks that a claimed
  uncertainty `U` is at least the GCI, with three or two meshes.

## Main statements

* `GridConvergence.Check.gci_le`: **a passed check gives `GCI ≤ U`**, with the real logarithm,
  power and square root of Table 8.1 and Eq. (8.78).
* `GridConvergence.TwoCheck.gci_le`: the same with two meshes (`F_s = 3`, `p = p_f`).
* `GridConvergence.rpow_observedOrder`: `r ^ p̂ = R`.

## Implementation notes

The checker accepts only monotone convergence (`R > 0`): with oscillating results the observed
order is undefined and Table 8.1 does not apply. The GCI is an estimate of uncertainty, not a
bound on the error: Roache aimed at 95% coverage, and Oberkampf and Roy (Section 8.6.2) note
that the rule needs testing; far from the asymptotic range no factor of safety is guaranteed to
be conservative (Section 8.6.1). The meshes must be refined systematically (Section 5.4), and
round-off and iterative errors be small (Section 8.3.3.5): that is evidence, not checked.

## Tags

solution verification, grid convergence index, Richardson extrapolation, discretization error,
mesh refinement, CFD

## Summary

- Contents: Roache's grid convergence index, rule of Oberkampf and Roy (2010), Table 8.1
- Results: **a claimed numerical uncertainty is at least the GCI, checked exactly**
-/

@[expose] public section

namespace Englib

namespace Verification

namespace GridConvergence

/-- Factor of safety when the observed order agrees with the formal order: `1.25`
(Oberkampf and Roy 2010, Table 8.1; Roache 1998). -/
def fsAsymptotic : ℚ := 5 / 4

/-- Factor of safety otherwise, and with two meshes: `3` (Oberkampf and Roy 2010, Table 8.1 and
Section 8.6.2; Roache 1998). -/
def fsOther : ℚ := 3

/-- Agreement of the observed and formal orders: relative difference at most `0.1`
(Oberkampf and Roy 2010, Table 8.1). -/
def agreement : ℚ := 1 / 10

/-- Smallest order used in the GCI when the orders disagree: `0.5` (Oberkampf and Roy 2010,
Table 8.1). -/
def minOrder : ℚ := 1 / 2

/-- The ratio `R = (f₃ − f₂) / (f₂ − f₁)` of the changes between meshes (fine `f₁`, coarse `f₃`). -/
def ratio {K : Type*} [Field K] (f₁ f₂ f₃ : K) : K := (f₃ - f₂) / (f₂ - f₁)

/-- The factor of safety and the order of Table 8.1 (Oberkampf and Roy 2010), over the reals:
`(1.25, p_f)` when `|p̂ − p_f| / p_f ≤ 0.1`, else `(3, min (max (0.5, p̂), p_f))`, with
`p̂ = ln R / ln r` (Eq. (8.70)). -/
noncomputable def table81 (r : ℝ) (pf : ℕ) (f₁ f₂ f₃ : ℝ) : ℝ × ℝ :=
  let p := observedOrder r (ratio f₁ f₂ f₃) 1
  if |p - pf| / pf ≤ (agreement : ℝ) then ((fsAsymptotic : ℝ), (pf : ℝ))
  else ((fsOther : ℝ), min (max (minOrder : ℝ) p) pf)

/-- The grid convergence index `F_s / (r ^ p − 1) · |f₂ − f₁|` (Oberkampf and Roy 2010,
Eq. (8.78)), in the units of the result. -/
noncomputable def gci (fs r p f₁ f₂ : ℝ) : ℝ := fs / (r ^ p - 1) * |f₂ - f₁|

/-- **`r ^ p̂ = R`**: the order observed on three meshes undoes the ratio (`r > 1`, `R > 0`). -/
theorem rpow_observedOrder {r R : ℝ} (hr : 1 < r) (hR : 0 < R) :
    r ^ observedOrder r R 1 = R := by
  have hr0 : 0 < r := by linarith
  have hl : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  unfold observedOrder
  rw [Real.rpow_def_of_pos hr0, div_one, mul_div_cancel₀ _ hl, Real.exp_log hR]

/-- Which line of Table 8.1 applies, and which power `r ^ p` it uses, decided with fractions:
the orders agree; they do not and `p̂ ≥ p_f` (so `p = p_f`); `1/2 ≤ p̂ < p_f` (so `p = p̂`,
`r ^ p = R`); `p̂ < 1/2` (so `p = 1/2`, `r ^ p = √r`). -/
inductive Case where
  /-- `|p̂ − p_f| / p_f ≤ 0.1`. -/
  | agree
  /-- Disagree, `p̂ ≥ p_f`. -/
  | formal
  /-- Disagree, `1/2 ≤ p̂ < p_f`. -/
  | observed
  /-- `p̂ < 1/2`. -/
  | half
  deriving DecidableEq, Repr

/-- The case in words, for messages. -/
def Case.describe : Case → String
  | .agree => "observed and formal orders agree within 10%, p = p_f"
  | .formal => "orders disagree, observed above formal, p = p_f"
  | .observed => "orders disagree, p = observed order"
  | .half => "orders disagree, observed below 1/2, p = 1/2"

/-- The case of Table 8.1, from `r`, `p_f` and `R`. -/
def caseOf (r : ℚ) (pf : ℕ) (R : ℚ) : Case :=
  if r ^ (9 * pf) ≤ R ^ 10 ∧ R ^ 10 ≤ r ^ (11 * pf) then .agree
  else if r ^ pf ≤ R then .formal
  else if r ≤ R ^ 2 then .observed
  else .half

/-- The factor of safety of a case. -/
def Case.fs : Case → ℚ
  | .agree => fsAsymptotic
  | _ => fsOther

/-- That `U` is at least the GCI, for a case: `F_s |Δ| ≤ U (r ^ p − 1)`, with `r ^ p` equal to
`r ^ p_f`, `R` or `√r` (squared out, `U ≥ 0`). -/
def Case.Bound (c : Case) (r : ℚ) (pf : ℕ) (R Δ U : ℚ) : Prop :=
  match c with
  | .agree | .formal => c.fs * |Δ| ≤ U * (r ^ pf - 1)
  | .observed => c.fs * |Δ| ≤ U * (R - 1)
  | .half => (U + c.fs * |Δ|) ^ 2 ≤ U ^ 2 * r

instance (c : Case) (r : ℚ) (pf : ℕ) (R Δ U : ℚ) : Decidable (c.Bound r pf R Δ U) := by
  cases c <;> unfold Case.Bound <;> infer_instance

/-- The check with three meshes: `r > 1`, `p_f ≥ 1`, results that change (`f₂ ≠ f₁`) and
converge monotonically (`R > 0`), `U ≥ 0`, and `U` at least the GCI of Table 8.1. -/
def Check (r : ℚ) (pf : ℕ) (f₁ f₂ f₃ U : ℚ) : Prop :=
  1 < r ∧ 0 < pf ∧ f₂ ≠ f₁ ∧ 0 < ratio f₁ f₂ f₃ ∧ 0 ≤ U ∧
    (caseOf r pf (ratio f₁ f₂ f₃)).Bound r pf (ratio f₁ f₂ f₃) (f₂ - f₁) U

instance (r : ℚ) (pf : ℕ) (f₁ f₂ f₃ U : ℚ) : Decidable (Check r pf f₁ f₂ f₃ U) := by
  unfold Check; infer_instance

/-- The check with two meshes: `r > 1`, `p_f ≥ 1`, `U ≥ 0` and `3 |f₂ − f₁| ≤ U (r ^ p_f − 1)`. -/
def TwoCheck (r : ℚ) (pf : ℕ) (f₁ f₂ U : ℚ) : Prop :=
  1 < r ∧ 0 < pf ∧ 0 ≤ U ∧ fsOther * |f₂ - f₁| ≤ U * (r ^ pf - 1)

instance (r : ℚ) (pf : ℕ) (f₁ f₂ U : ℚ) : Decidable (TwoCheck r pf f₁ f₂ U) := by
  unfold TwoCheck; infer_instance

lemma gci_le_of {fs ρ Δ U : ℝ} (hρ : 1 < ρ) (h : fs * |Δ| ≤ U * (ρ - 1)) :
    fs / (ρ - 1) * |Δ| ≤ U := by
  have : 0 < ρ - 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ this]
  linarith

/-- **Two meshes: a passed check gives `GCI ≤ U`** with `F_s = 3` and `p = p_f`. -/
theorem TwoCheck.gci_le {r : ℚ} {pf : ℕ} {f₁ f₂ U : ℚ} (h : TwoCheck r pf f₁ f₂ U) :
    gci (fsOther : ℝ) r pf f₁ f₂ ≤ U := by
  obtain ⟨hr, hpf, -, hb⟩ := h
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  unfold gci
  rw [Real.rpow_natCast]
  refine gci_le_of (one_lt_pow₀ hr' hpf.ne') ?_
  have := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at this
  simpa [abs_sub_comm] using this

/-- `m / q ≤ p̂ ↔ r ^ m ≤ R ^ q` with fractions cast to the reals (`R > 0`). -/
lemma le_order_iff {r R : ℚ} (hr : 1 < r) (hR : 0 < R) (m : ℕ) {q : ℕ} (hq : 0 < q) :
    ((m : ℝ) / q ≤ observedOrder r R 1) ↔ r ^ m ≤ R ^ q := by
  have h := le_observedOrder_iff (r := (r : ℝ)) (ec := R) (ef := 1) (by exact_mod_cast hr)
    (by exact_mod_cast hR) one_pos (m : ℤ) hq
  rw [div_one, zpow_natCast] at h
  push_cast at h
  rw [h]
  exact_mod_cast Iff.rfl

/-- `p̂ ≤ m / q ↔ R ^ q ≤ r ^ m`. -/
lemma order_le_iff {r R : ℚ} (hr : 1 < r) (hR : 0 < R) (m : ℕ) {q : ℕ} (hq : 0 < q) :
    (observedOrder r R 1 ≤ (m : ℝ) / q) ↔ R ^ q ≤ r ^ m := by
  have h := observedOrder_le_iff (r := (r : ℝ)) (ec := R) (ef := 1) (by exact_mod_cast hr)
    (by exact_mod_cast hR) one_pos (m : ℤ) hq
  rw [div_one, zpow_natCast] at h
  push_cast at h
  rw [h]
  exact_mod_cast Iff.rfl

/-- The agreement test of Table 8.1 is the comparison `r ^ (9 p_f) ≤ R¹⁰ ≤ r ^ (11 p_f)`. -/
lemma agree_iff {r R : ℚ} (hr : 1 < r) (hR : 0 < R) {pf : ℕ} (hpf : 0 < pf) :
    (|observedOrder r R 1 - pf| / pf ≤ (agreement : ℝ)) ↔
      (r ^ (9 * pf) ≤ R ^ 10 ∧ R ^ 10 ≤ r ^ (11 * pf)) := by
  have hp : (0 : ℝ) < pf := by exact_mod_cast hpf
  rw [← le_order_iff hr hR (9 * pf) (by norm_num), ← order_le_iff hr hR (11 * pf) (by norm_num),
    div_le_iff₀ hp, abs_sub_le_iff]
  simp only [agreement]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Three meshes: a passed check gives `GCI ≤ U`**, with the factor of safety and the order of
Table 8.1 and the real power `r ^ p` of Eq. (8.78). -/
theorem Check.gci_le {r : ℚ} {pf : ℕ} {f₁ f₂ f₃ U : ℚ} (h : Check r pf f₁ f₂ f₃ U) :
    gci (table81 r pf f₁ f₂ f₃).1 r (table81 r pf f₁ f₂ f₃).2 f₁ f₂ ≤ U := by
  obtain ⟨hr, hpf, -, hR, hU, hb⟩ := h
  set R := ratio f₁ f₂ f₃ with hRdef
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hratio : ratio (f₁ : ℝ) f₂ f₃ = (R : ℝ) := by simp [hRdef, ratio]
  have hpf1 : (1 : ℝ) ≤ pf := by exact_mod_cast hpf
  set x := observedOrder r R 1 with hx
  have hΔ : |(f₂ : ℝ) - f₁| = ((|f₂ - f₁| : ℚ) : ℝ) := by push_cast; rfl
  unfold table81 gci
  simp only [hratio, ← hx]
  by_cases hA : r ^ (9 * pf) ≤ R ^ 10 ∧ R ^ 10 ≤ r ^ (11 * pf)
  · -- the orders agree: `F_s = 1.25`, `p = p_f`
    have hc : caseOf r pf R = .agree := by simp [caseOf, hA]
    have hA' : |x - pf| / pf ≤ (agreement : ℝ) := (agree_iff hr hR hpf).2 hA
    simp only [hA', ↓reduceIte, Real.rpow_natCast]
    rw [hc] at hb
    refine gci_le_of (one_lt_pow₀ hr' hpf.ne') ?_
    have := (Rat.cast_le (K := ℝ)).2 hb
    push_cast at this
    rw [hΔ]; push_cast; simpa [Case.fs] using this
  · simp only [show ¬ (|x - pf| / pf ≤ (agreement : ℝ)) from
      fun h' => hA ((agree_iff hr hR hpf).1 h'), ↓reduceIte]
    by_cases hF : r ^ pf ≤ R
    · -- `p̂ ≥ p_f`: `p = p_f`
      have hc : caseOf r pf R = .formal := by simp [caseOf, hA, hF]
      have hxp : (pf : ℝ) ≤ x := by
        have := (le_order_iff hr hR pf (q := 1) one_pos).2 (by simpa using hF)
        simpa using this
      have hmax : max (minOrder : ℝ) x = x := max_eq_right (by
        simp only [minOrder]; push_cast; linarith)
      rw [hmax, min_eq_right hxp, Real.rpow_natCast]
      rw [hc] at hb
      refine gci_le_of (one_lt_pow₀ hr' hpf.ne') ?_
      have := (Rat.cast_le (K := ℝ)).2 hb
      push_cast at this
      rw [hΔ]; push_cast; simpa [Case.fs] using this
    · have hxp : x < pf := by
        by_contra hn
        have hn := not_lt.mp hn
        exact hF (by simpa using (le_order_iff hr hR pf (q := 1) one_pos).1 (by simpa using hn))
      by_cases hH : r ≤ R ^ 2
      · -- `1/2 ≤ p̂ < p_f`: `p = p̂`, `r ^ p = R`
        have hc : caseOf r pf R = .observed := by simp [caseOf, hA, hF, hH]
        have hhalf : (1 : ℝ) / 2 ≤ x := by
          have := (le_order_iff hr hR 1 (q := 2) two_pos).2 (by simpa using hH)
          simpa using this
        have hmax : max (minOrder : ℝ) x = x := max_eq_right (by
          simp only [minOrder]; push_cast; linarith)
        rw [hmax, min_eq_left hxp.le, hx, rpow_observedOrder hr' hR']
        rw [hc] at hb
        have hR1 : (1 : ℝ) < R := by
          have hr2 : (r : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hH
          nlinarith
        refine gci_le_of hR1 ?_
        have := (Rat.cast_le (K := ℝ)).2 hb
        push_cast at this
        rw [hΔ]; push_cast; simpa [Case.fs] using this
      · -- `p̂ < 1/2`: `p = 1/2`, `r ^ p = √r`
        have hc : caseOf r pf R = .half := by simp [caseOf, hA, hF, hH]
        have hxh : x < 1 / 2 := by
          by_contra hn
          have hn := not_lt.mp hn
          exact hH (by simpa using (le_order_iff hr hR 1 (q := 2) two_pos).1 (by simpa using hn))
        have hmax : max (minOrder : ℝ) x = 1 / 2 := by
          simp only [minOrder]; push_cast; exact max_eq_left hxh.le
        rw [hmax, min_eq_left (by linarith), ← Real.sqrt_eq_rpow]
        rw [hc] at hb
        have hs : 1 < Real.sqrt r := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_lt_sqrt (by norm_num) hr'
        refine gci_le_of hs ?_
        simp only [Case.Bound, Case.fs, fsOther] at hb
        have hb' := (Rat.cast_le (K := ℝ)).2 hb
        push_cast at hb'
        have hU' : (0 : ℝ) ≤ U := by exact_mod_cast hU
        have hsq : (U : ℝ) + 3 * |(f₂ : ℝ) - f₁| ≤ U * Real.sqrt r := by
          have h0 : (0 : ℝ) ≤ U + 3 * |(f₂ : ℝ) - f₁| := by positivity
          have := Real.sqrt_le_sqrt hb'
          rwa [Real.sqrt_sq h0, Real.sqrt_mul (by positivity), Real.sqrt_sq hU'] at this
        simp only [fsOther]
        push_cast
        linarith

end GridConvergence

end Verification

end Englib
