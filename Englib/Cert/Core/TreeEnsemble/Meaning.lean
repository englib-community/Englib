/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.TreeEnsemble
public import Englib.Core.TreeEnsemble

/-!
# What a verified `tree-ensemble-proof` certificate proves

The meaning of `Englib.Cert.Core.TreeEnsemble`, apart so that the checker runs without Mathlib.
The inputs are elements of any ordered field, such as the real numbers; `none` stands for a missing
value.

## Main statements

* `Cert.VerifiedTreeEnsemble.claims_hold`: **every input of the box meets every claim**, for every
  output the program may give (`TreeEnsemble.Model.Runs`: sums in any order, each addition
  rounded, or exact).
* `Cert.VerifiedTreeEnsemble.above_holds`: a claim `above: [a, b]`, output by output.
* `Cert.VerifiedTreeEnsemble.trends_hold`, `Cert.VerifiedTreeEnsemble.trends_run`: **raising the
  input never lowers the weighted output**, in exact arithmetic, and as run within the tolerance.
* `Cert.VerifiedTreeEnsemble.trends_monotone`: with `eachTree`, the trend survives a monotone
  rounding in a fixed order, with no tolerance.
* `Cert.VerifiedTreeEnsemble.rounded_mem`: with `inputFormat`, inputs rounded first stay in the
  box, so all of the above holds for them.

## Tags

certificate, decision tree, random forest, gradient boosting, monotonicity
-/

@[expose] public section

namespace Englib.Cert

open Englib.TreeEnsemble

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Every input of the box meets every claim**: whatever outputs `y` the program may give on an
input `x` of the box, `Σ w c · y c ≤ bound`, `<` if the claim is strict. -/
theorem VerifiedTreeEnsemble.claims_hold (V : VerifiedTreeEnsemble) {C : Claim}
    (hC : C ∈ V.claims) {x : ℕ → Option K} (hx : InBox V.box x) {y : ℕ → ℚ}
    (hy : ∀ c < V.M.base.size, V.M.Runs V.F V.e x c (y c)) :
    ((List.range V.M.base.size).map fun c => C.w.getD c 0 * y c).sum ≤ C.bound ∧
      (C.strict = true →
        ((List.range V.M.base.size).map fun c => C.w.getD c 0 * y c).sum < C.bound) :=
  V.M.claim_holds V.ok hC hx hy

/-- A weighted sum with weights `−1` for `a` and `1` for `b`. -/
lemma sum_unitWeights {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) (y : ℕ → ℚ) :
    ((List.range n).map fun c => ((unitWeights n a (-1)).set! b 1).getD c 0 * y c).sum =
      y b - y a := by
  have h : ∀ c ∈ List.range n, ((unitWeights n a (-1)).set! b 1).getD c 0 * y c =
      (if c = b then y b else 0) - if c = a then y a else 0 := by
    intro c hc
    have hc := List.mem_range.1 hc
    simp only [unitWeights, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds, Array.size_setIfInBounds, Array.size_replicate, hb, ha]
    by_cases h1 : c = b
    · subst h1; simp [Ne.symm hab]
    · by_cases h2 : c = a
      · subst h2; simp [h1, Ne.symm hab]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2, hc]
  rw [List.map_congr_left h]
  have aux : ∀ (l : List ℕ) (d : ℕ) (v : ℚ), l.Nodup →
      (l.map fun c => if c = d then v else 0).sum = if d ∈ l then v else 0 := by
    intro l d v hl
    induction l with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.sum_cons, ih h2]
      by_cases hd : c = d
      · subst hd; simp [h1]
      · simp [hd, Ne.symm hd]
  have sub : ∀ (l : List ℕ) (f g : ℕ → ℚ),
      (l.map fun c => f c - g c).sum = (l.map f).sum - (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons c l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [sub, aux _ _ _ List.nodup_range, aux _ _ _ List.nodup_range]
  simp [ha, hb]

/-- **Output `a` is above output `b` on the whole box** by more than `margin`: the meaning of the
claim that `above: [a, b]` stands for (`readClaim`). -/
theorem VerifiedTreeEnsemble.above_holds (V : VerifiedTreeEnsemble) {a b : ℕ} {margin : ℚ}
    {p : Splits} (ha : a < V.M.base.size) (hb : b < V.M.base.size) (hab : a ≠ b)
    (hC : ⟨(unitWeights V.M.base.size a (-1)).set! b 1, -margin, true, p⟩ ∈ V.claims)
    {x : ℕ → Option K} (hx : InBox V.box x) {y : ℕ → ℚ}
    (hy : ∀ c < V.M.base.size, V.M.Runs V.F V.e x c (y c)) : y b + margin < y a := by
  have := (V.claims_hold hC hx hy).2 rfl
  dsimp only at this
  rw [sum_unitWeights ha hb hab] at this
  linarith

/-- **Every trend holds in exact arithmetic**: for two inputs of the box that differ only in the
input of the trend, a number in both and at least as large in `x'`, the weighted sum of the exact
outputs is at least as large on `x'` (the weights carry the sign: `down` negates them). -/
theorem VerifiedTreeEnsemble.trends_hold (V : VerifiedTreeEnsemble) {T : Trend}
    (hT : T ∈ V.trends) {x x' : ℕ → Option K} (hx : InBox V.box x) (hx' : InBox V.box x')
    (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K} (hv : x T.j = some v) (hv' : x' T.j = some v')
    (hle : v ≤ v') :
    ((List.range V.M.base.size).map fun c => T.w.getD c 0 * V.M.output x c).sum ≤
      ((List.range V.M.base.size).map fun c => T.w.getD c 0 * V.M.output x' c).sum :=
  V.M.trend_holds V.ok hT hx hx' hne hv hv' hle

/-- **Every trend holds as run, within the tolerance of the certificate** (for a trend that is not
claimed for each tree alone). -/
theorem VerifiedTreeEnsemble.trends_run (V : VerifiedTreeEnsemble) {T : Trend}
    (hT : T ∈ V.trends) (hT' : T.each = false) {x x' : ℕ → Option K} (hx : InBox V.box x)
    (hx' : InBox V.box x') (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K}
    (hv : x T.j = some v) (hv' : x' T.j = some v') (hle : v ≤ v') {y y' : ℕ → ℚ}
    (hy : ∀ c < V.M.base.size, V.M.Runs V.F V.e x c (y c))
    (hy' : ∀ c < V.M.base.size, V.M.Runs V.F V.e x' c (y' c)) :
    ((List.range V.M.base.size).map fun c => T.w.getD c 0 * y c).sum ≤
      ((List.range V.M.base.size).map fun c => T.w.getD c 0 * y' c).sum + T.tol :=
  (V.M.trend_runs V.ok hT hx hx' hne hv hv' hle hy hy').2 hT'

/-- **A trend of each tree alone survives rounding**: a program that adds the base value `b` and
the trees of output `c` in one fixed order `o`, with any monotone rounding `rnd`, gives on `x'` at
least what it gives on `x` if `w c > 0`, at most that if `w c < 0`. Rounding to nearest is monotone
(`TreeEnsemble.roundRaw_mono`). -/
theorem VerifiedTreeEnsemble.trends_monotone (V : VerifiedTreeEnsemble) {T : Trend}
    (hT : T ∈ V.trends) (hT' : T.each = true) {x x' : ℕ → Option K} (hx : InBox V.box x)
    (hx' : InBox V.box x') (hne : ∀ i, i ≠ T.j → x' i = x i) {v v' : K}
    (hv : x T.j = some v) (hv' : x' T.j = some v') (hle : v ≤ v') {rnd : ℚ → ℚ}
    (hr : Monotone rnd) (o : Order) (b : ℚ) (c : ℕ) :
    (0 < T.w.getD c 0 → V.M.fixedRun rnd o b x c ≤ V.M.fixedRun rnd o b x' c) ∧
      (T.w.getD c 0 < 0 → V.M.fixedRun rnd o b x' c ≤ V.M.fixedRun rnd o b x c) :=
  V.M.trend_monotone V.ok hT hT' hx hx' hne hv hv' hle hr o b c

omit [IsStrictOrderedRing K] in
/-- **Inputs rounded first stay in the box**: with `inputFormat`, for a monotone rounding `rnd` that
keeps the numbers of the format (as every rounding of IEEE 754 does), an input of the box gives
an input of the box, for which the claims and trends hold. -/
theorem VerifiedTreeEnsemble.rounded_mem (V : VerifiedTreeEnsemble) {B : Float.Binary}
    (hB : V.inFmt = some B) {rnd : K → ℚ} (hr : Monotone rnd)
    (hfix : ∀ q : ℚ, B.IsFloat q → rnd ((q : ℚ) : K) = q) {x : ℕ → Option K}
    (hx : InBox V.box x) : InBox V.box fun j => (x j).map rnd := by
  have h := V.ends
  rw [hB] at h
  simp only [Option.all_some, endsIn, Bool.and_eq_true, decide_eq_true_eq] at h
  refine hx.rounded hr fun j r hj q hq => hfix q ?_
  have h2 := (Array.all_eq_true'.1 h.2) r (Array.mem_of_getElem? hj)
  simp only [Bool.and_eq_true] at h2
  have h3 : B.roundRaw q = q := by
    rcases hq with hq | hq
    · have := h2.1
      rw [Option.mem_def.1 hq] at this
      simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    · have := h2.2
      rw [Option.mem_def.1 hq] at this
      simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
  rw [← h3]
  exact B.isFloat_roundRaw h.1 q

end Englib.Cert
