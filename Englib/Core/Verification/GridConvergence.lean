/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Verification.GridConvergence.Defs
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Verification.Order

/-!
# Grid convergence index (solution verification)

When the exact solution is unknown, the discretization error of a result is estimated from the
same quantity computed on three systematically refined meshes: `f₁` (fine), `f₂`, `f₃` (coarse),
refined by a constant factor `r > 1`. With `R = (f₃ − f₂) / (f₂ − f₁)`, the observed order is
`p̂ = ln R / ln r`, and the grid convergence index turns the difference of the two finest
results into an uncertainty in the fine result:

  `GCI = F_s / (r^p − 1) · |f₂ − f₁|`.

The factor of safety `F_s` and the order `p` follow the rule `"gci-v1"`: if
`|p̂ − p_f| / p_f ≤ 0.1`, with `p_f` the formal order, then `F_s = 1.25` and `p = p_f`;
otherwise `F_s = 3` and `p = min (max (0.5, p̂), p_f)`. With two meshes only, `F_s = 3` and
`p = p_f`. A different rule is a different version.

Sources: the factors of safety `1.25` and `3` and the agreement within 10 % are those of
C. J. Roy, "Review of discretization error estimators in scientific computing", AIAA paper
2010-126 (2010), Section on the factor of safety and Table 1, a work of the U.S. Government
(that table bounds the order below by `0.1`). The lower bound `0.5` on the order is that of
W. L. Oberkampf and C. J. Roy, *Verification and Validation in Scientific Computing*,
Cambridge University Press (2010), Section 8.6.2, Table 8.1, restated in the open-access
article of Lurie et al., Front. Med. Eng. (2025), doi:10.3389/fmede.2025.1606951, Section 2.4.

Every case is decided with fractions: the agreement test is `r ^ (9 p_f) ≤ R¹⁰ ≤ r ^ (11 p_f)`,
`r ^ p̂ = R` exactly, and when `p = 1/2`, `U ≥ F_s |f₂ − f₁| / (√r − 1)` is
`(U + F_s |f₂ − f₁|)² ≤ U² r` for `U ≥ 0`.

## Main definitions

* `GridConvergence.fsAsymptotic`, `fsOther`, `agreement`, `minOrder`: the constants of the rule.
* `GridConvergence.table81`: the factor of safety and the order of the rule, over the reals.
* `GridConvergence.gci`: the grid convergence index.
* `GridConvergence.Check`, `GridConvergence.TwoCheck`: decidable checks that a claimed
  uncertainty `U` is at least the GCI, with three or two meshes.

## Main statements

* `GridConvergence.Check.gci_le`: **a passed check gives `GCI ≤ U`**, with the real logarithm,
  power and square root of the rule and of the GCI.
* `GridConvergence.TwoCheck.gci_le`: the same with two meshes (`F_s = 3`, `p = p_f`).
* `GridConvergence.rpow_observedOrder`: `r ^ p̂ = R`.

## Implementation notes

The checker accepts only monotone convergence (`R > 0`): with oscillating results the observed
order is undefined and the rule does not apply. The GCI is an estimate of uncertainty, not a
bound on the error: it aims at about 95% coverage, and the rule needs testing; far from the
asymptotic range no factor of safety is guaranteed to be conservative. The meshes must be
refined systematically, and round-off and iterative errors be small: that is evidence, not
checked.

## Tags

solution verification, grid convergence index, Richardson extrapolation, discretization error,
mesh refinement, CFD

## Summary

- Contents: grid convergence index, with a fixed rule for its factor of safety and order
- Results: **a claimed numerical uncertainty is at least the GCI, checked exactly**
-/

@[expose] public section

namespace Englib

namespace Verification

namespace GridConvergence

/-- The ratio `R = (f₃ − f₂) / (f₂ − f₁)` of the changes between meshes (fine `f₁`, coarse `f₃`). -/
def ratio {K : Type*} [Field K] (f₁ f₂ f₃ : K) : K := (f₃ - f₂) / (f₂ - f₁)

/-- The checker's `ratioQ` (over `ℚ`, in `Defs`, written by hand) is `ratio`. -/
theorem ratioQ_eq (f₁ f₂ f₃ : ℚ) : ratioQ f₁ f₂ f₃ = ratio f₁ f₂ f₃ := rfl

/-- The factor of safety and the order of the rule `"gci-v1"`, over the reals:
`(1.25, p_f)` when `|p̂ − p_f| / p_f ≤ 0.1`, else `(3, min (max (0.5, p̂), p_f))`, with
`p̂ = ln R / ln r`. -/
noncomputable def table81 (r : ℝ) (pf : ℕ) (f₁ f₂ f₃ : ℝ) : ℝ × ℝ :=
  let p := observedOrder r (ratio f₁ f₂ f₃) 1
  if |p - pf| / pf ≤ (agreement : ℝ) then ((fsAsymptotic : ℝ), (pf : ℝ))
  else ((fsOther : ℝ), min (max (minOrder : ℝ) p) pf)

/-- The grid convergence index `F_s / (r ^ p − 1) · |f₂ − f₁|`, in the units of the result. -/
noncomputable def gci (fs r p f₁ f₂ : ℝ) : ℝ := fs / (r ^ p - 1) * |f₂ - f₁|

/-- **`r ^ p̂ = R`**: the order observed on three meshes undoes the ratio (`r > 1`, `R > 0`). -/
theorem rpow_observedOrder {r R : ℝ} (hr : 1 < r) (hR : 0 < R) :
    r ^ observedOrder r R 1 = R := by
  have hr0 : 0 < r := by linarith
  have hl : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  unfold observedOrder
  rw [Real.rpow_def_of_pos hr0, div_one, mul_div_cancel₀ _ hl, Real.exp_log hR]

/-- That `U` is at least the GCI, for a case: `F_s |Δ| ≤ U (r ^ p − 1)`, with `r ^ p` equal to
`r ^ p_f`, `R` or `√r` (squared out, `U ≥ 0`). -/
def Case.Bound (c : Case) (r : ℚ) (pf : ℕ) (R Δ U : ℚ) : Prop :=
  match c with
  | .agree | .formal => c.fs * |Δ| ≤ U * (r ^ pf - 1)
  | .observed => c.fs * |Δ| ≤ U * (R - 1)
  | .half => (U + c.fs * |Δ|) ^ 2 ≤ U ^ 2 * r

instance (c : Case) (r : ℚ) (pf : ℕ) (R Δ U : ℚ) : Decidable (c.Bound r pf R Δ U) := by
  cases c <;> unfold Case.Bound <;> infer_instance

/-- The checker's `Case.BoundQ` (over `ℚ`, in `Defs`, written by hand) is `Case.Bound`. -/
theorem Case.BoundQ_eq (c : Case) (r : ℚ) (pf : ℕ) (R Δ U : ℚ) :
    c.BoundQ r pf R Δ U = c.Bound r pf R Δ U := by
  cases c <;> simp only [Case.BoundQ, Case.Bound, Rat.abs_eq_abs]

/-- The check with three meshes: `r > 1`, `p_f ≥ 1`, results that change (`f₂ ≠ f₁`) and
converge monotonically (`R > 0`), `U ≥ 0`, and `U` at least the GCI of the rule. -/
def Check (r : ℚ) (pf : ℕ) (f₁ f₂ f₃ U : ℚ) : Prop :=
  1 < r ∧ 0 < pf ∧ f₂ ≠ f₁ ∧ 0 < ratio f₁ f₂ f₃ ∧ 0 ≤ U ∧
    (caseOf r pf (ratio f₁ f₂ f₃)).Bound r pf (ratio f₁ f₂ f₃) (f₂ - f₁) U

instance (r : ℚ) (pf : ℕ) (f₁ f₂ f₃ U : ℚ) : Decidable (Check r pf f₁ f₂ f₃ U) := by
  unfold Check; infer_instance

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`, written by hand) is `Check`. -/
theorem CheckQ_eq (r : ℚ) (pf : ℕ) (f₁ f₂ f₃ U : ℚ) :
    CheckQ r pf f₁ f₂ f₃ U = Check r pf f₁ f₂ f₃ U := by
  simp only [CheckQ, Check, ratioQ_eq, Case.BoundQ_eq]

/-- The check with two meshes: `r > 1`, `p_f ≥ 1`, `U ≥ 0` and `3 |f₂ − f₁| ≤ U (r ^ p_f − 1)`. -/
def TwoCheck (r : ℚ) (pf : ℕ) (f₁ f₂ U : ℚ) : Prop :=
  1 < r ∧ 0 < pf ∧ 0 ≤ U ∧ fsOther * |f₂ - f₁| ≤ U * (r ^ pf - 1)

/-- The checker's `TwoCheckQ` (over `ℚ`, in `Defs`) is `TwoCheck`. -/
theorem TwoCheckQ_eq (r : ℚ) (pf : ℕ) (f₁ f₂ U : ℚ) :
    TwoCheckQ r pf f₁ f₂ U = TwoCheck r pf f₁ f₂ U :=
  by simp only [TwoCheckQ, TwoCheck, Rat.abs_eq_abs]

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

/-- The agreement test of the rule is the comparison `r ^ (9 p_f) ≤ R¹⁰ ≤ r ^ (11 p_f)`. -/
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
the rule and the real power `r ^ p` of the GCI. -/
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
