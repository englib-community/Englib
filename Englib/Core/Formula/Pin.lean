/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Pin.Defs
public import Englib.Core.Formula.MeanValue

/-!
# Fewer inputs to cut: pinning inputs at an end of their range

To check that a formula stays above a lower limit on a box of input ranges, the checker cuts the
box into pieces. With many inputs this takes many pieces. But if the formula never falls when
input `k` grows (its slope in `k` is never below 0 on the box), its lowest values are found with
input `k` at the low end of its range. So input `k` can be *pinned* there: its range becomes a
single value, and it never needs cutting. Mirrored: an input in which the formula never rises is
pinned at its high end; for an upper limit, the ends swap.

The lower and the upper limit are checked separately, because they pin inputs at different ends.
At every cut the slopes are computed again on the smaller piece, where they more often keep one
sign.

For a positive formula the direction can also be read on its logarithm, in which products are sums
(`logOf`): the slope range of `x e^(−x y)` mixes its two parts and holds both signs, while the
slope of `log x − x y` is `1/x − y`, whose sign is often clear. A positive formula rises exactly
where its logarithm rises.

## Main definitions

* `Formula.logOf`: the logarithm of a formula, with products turned into sums.
* `Formula.dirOk`: the formula only rises (or only falls) in one input on the box.
* `Formula.pinEnd`: the box with every such input pinned at the right end.
* `Formula.checkSide`, `Formula.checkPinned`: the checks, with cutting.

## Main statements

* `Formula.eval_logOf`: **where the range of `logOf f` exists, `f` is positive and `logOf f` is
  its logarithm**.
* `Formula.dirOk_spec`: **what `dirOk` says is true along the input**.
* `Formula.exists_pinned`: **for every point of the box there is a point of the pinned box where
  the formula is at least as low (or as high)**.
* `Formula.holds_of_checkPinned`: **if the check passes, every value in the box is within the
  limits**.

## Tags

interval arithmetic, monotonicity, branch and bound, global optimisation

## Summary

- Contents: fixing an input at one end of its range
- Results: **where a formula only rises in an input, its lowest value is at the low end of that
  input's range**
-/

@[expose] public section

namespace Englib

namespace Formula

/-- `a` is at least as far towards the side being checked as `b`: `a ≤ b` when checking a lower
limit (`toMin`), `b ≤ a` when checking an upper one. -/
def AsFar (toMin : Bool) (a b : ℝ) : Prop := if toMin then a ≤ b else b ≤ a

lemma asFar_trans {toMin : Bool} {a b c : ℝ} (h1 : AsFar toMin a b) (h2 : AsFar toMin b c) :
    AsFar toMin a c := by
  cases toMin <;> simp only [AsFar, Bool.false_eq_true, ite_false, ite_true] at * <;> linarith

/-! ### Which way the formula goes in one input -/

/-- Where the range of `log g` exists, `g` is positive. -/
lemma pos_of_enclose_log {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {g : Formula}
    {I : Interval ℚ} (h : enclose box (log g) = some I) : 0 < eval x g := by
  simp only [enclose] at h
  cases hg : enclose box g <;> rw [hg] at h <;> simp only [reduceCtorEq] at h
  rename_i J
  unfold logI at h
  split_ifs at h with hc
  have hm := mem_enclose hx g hg
  have h1 : ((J.lo : ℚ) : ℝ) ≤ eval x g := hm.1
  have h0 : (0 : ℝ) < J.lo := by exact_mod_cast hc.1
  linarith

/-- Any other part `g`: `logOf g` is `log g`, whose range exists only for a positive `g`. -/
lemma log_base {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {g : Formula}
    (e : logOf g = log g) {I : Interval ℚ} (h : enclose box (logOf g) = some I) :
    0 < eval x g ∧ eval x (logOf g) = Real.log (eval x g) := by
  rw [e] at h ⊢
  exact ⟨pos_of_enclose_log hx h, rfl⟩

/-- **Where the range of `logOf f` exists, `f` is positive and `logOf f` is its logarithm.** -/
theorem eval_logOf {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box (logOf f) = some I →
      0 < eval x f ∧ eval x (logOf f) = Real.log (eval x f) := by
  intro f
  induction f with
  | mul a b iha ihb =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a) <;> cases hb : enclose box (logOf b) <;>
      rw [ha, hb] at h <;> simp only [reduceCtorEq] at h
    obtain ⟨pa, ea⟩ := iha ha
    obtain ⟨pb, eb⟩ := ihb hb
    refine ⟨mul_pos pa pb, ?_⟩
    simp only [logOf, eval, ea, eb]
    rw [Real.log_mul pa.ne' pb.ne']
  | div a b iha ihb =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a) <;> cases hb : enclose box (logOf b) <;>
      rw [ha, hb] at h <;> simp only [reduceCtorEq] at h
    obtain ⟨pa, ea⟩ := iha ha
    obtain ⟨pb, eb⟩ := ihb hb
    refine ⟨div_pos pa pb, ?_⟩
    simp only [logOf, eval, ea, eb]
    rw [Real.log_div pa.ne' pb.ne']
  | pow a n iha =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a) <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    obtain ⟨pa, ea⟩ := iha ha
    refine ⟨pow_pos pa n, ?_⟩
    simp only [logOf, eval, ea, Real.log_pow]
    push_cast
    ring
  | exp a _ =>
    intro I _
    exact ⟨Real.exp_pos _, by simp [logOf, eval]⟩
  | sqrt a iha =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a)
    · rw [ha] at h
      simp at h
    · obtain ⟨pa, ea⟩ := iha ha
      refine ⟨Real.sqrt_pos.2 pa, ?_⟩
      simp only [logOf, eval, ea, Real.log_sqrt pa.le]
      push_cast
      ring
  | minOf a b iha ihb =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a) <;> cases hb : enclose box (logOf b) <;>
      rw [ha, hb] at h <;> simp only [reduceCtorEq] at h
    obtain ⟨pa, ea⟩ := iha ha
    obtain ⟨pb, eb⟩ := ihb hb
    refine ⟨lt_min pa pb, ?_⟩
    simp only [logOf, eval, ea, eb]
    exact (Real.strictMonoOn_log.monotoneOn.map_min pa pb).symm
  | _ => exact fun h => log_base hx rfl h

/-- Input `k` moves `f` only up (`up`) or only down on the box: by the sign of the slope range
of `f`, or else, for a positive formula, by the sign of the slope range of its logarithm
`logOf f` (in which products are sums, so their parts no longer hide each other). -/
def dirOk (up : Bool) (f : Formula) (box : Array (Interval ℚ)) (k : ℕ) : Bool :=
  (match slope box k f with
    | some S => if up then decide (0 ≤ S.lo) else decide (S.hi ≤ 0)
    | none => false) ||
  ((enclose box (logOf f)).isSome &&
    match slope box k (logOf f) with
    | some S => if up then decide (0 ≤ S.lo) else decide (S.hi ≤ 0)
    | none => false)

/-- The checker's `dirOkQ` (over `ℚ`, in `Defs`) is `dirOk`. -/
theorem dirOkQ_eq (up : Bool) (f : Formula) (box : Array (Interval ℚ)) (k : ℕ) :
    dirOkQ up f box k = dirOk up f box k :=
  by simp only [dirOkQ, dirOk, Englib.Formula.slopeQ_eq, Englib.Formula.encloseQ_eq]; rfl

/-- **What `dirOk` gives**: along input `k`, between any two values of its range, the formula
only rises (`up`) or only falls, whatever the other inputs in the box. -/
theorem dirOk_spec {up : Bool} {f : Formula} {box : Array (Interval ℚ)} {k : ℕ}
    (h : dirOk up f box k = true) (hk : k < box.size) {x : ℕ → ℝ} (hx : InBox box x) {s t : ℝ}
    (hs : Interval.Mem s (toR box[k])) (ht : Interval.Mem t (toR box[k])) (hst : s ≤ t) :
    if up then eval (Function.update x k s) f ≤ eval (Function.update x k t) f
    else eval (Function.update x k t) f ≤ eval (Function.update x k s) f := by
  have hx' : InBox box (Function.update x k (x k)) := by rw [Function.update_eq_self]; exact hx
  have hin : ∀ u : ℝ, Interval.Mem u (toR box[k]) → InBox box (Function.update x k u) :=
    fun u hu => inBox_update_self hx' hk hu
  have hts : 0 ≤ t - s := by linarith
  -- The sign of a slope range gives the order of two values.
  have sign : ∀ (g : Formula) (S : Interval ℚ), slope box k g = some S →
      (if up then decide (0 ≤ S.lo) else decide (S.hi ≤ 0)) = true →
      if up then eval (Function.update x k s) g ≤ eval (Function.update x k t) g
      else eval (Function.update x k t) g ≤ eval (Function.update x k s) g := by
    intro g S hS hsg
    obtain ⟨σ, hσ, e⟩ := slope_mem (hin s hs) (hin t ht) g hS
    have h1' : ((S.lo : ℚ) : ℝ) ≤ σ := hσ.1
    have h2' : σ ≤ ((S.hi : ℚ) : ℝ) := hσ.2
    cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at hsg ⊢
    · have : (S.hi : ℝ) ≤ 0 := by exact_mod_cast hsg
      nlinarith
    · have : (0 : ℝ) ≤ S.lo := by exact_mod_cast hsg
      nlinarith
  unfold dirOk at h
  rcases Bool.or_eq_true _ _ ▸ h with h1 | h2
  · split at h1
    · rename_i S hS
      exact sign f S hS h1
    · exact absurd h1 (by simp)
  · -- Through the logarithm: `f = exp (logOf f)`, and `exp` keeps the order.
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h2
    obtain ⟨⟨I, hI⟩, h3⟩ := h2
    split at h3
    · rename_i S hS
      have hl := sign (logOf f) S hS h3
      obtain ⟨ps, es⟩ := eval_logOf (hin s hs) f hI
      obtain ⟨pt, et⟩ := eval_logOf (hin t ht) f hI
      rw [es, et] at hl
      cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl ⊢
      · exact (Real.log_le_log_iff pt ps).1 hl
      · exact (Real.log_le_log_iff ps pt).1 hl
    · exact absurd h3 (by simp)

/-- Pin input `k` of `b` if `f` only rises or only falls in input `k` on the box `box0`
(`dirOk`). -/
def pinAt (toMin : Bool) (f : Formula) (box0 : Array (Interval ℚ)) (k : ℕ)
    (b : Array (Interval ℚ)) : Array (Interval ℚ) :=
  if hk : k < b.size then
    if dirOk true f box0 k then
      b.set k (Interval.const (pinVal toMin true (box0.getD k ⟨0, 0⟩))) hk
    else if dirOk false f box0 k then
      b.set k (Interval.const (pinVal toMin false (box0.getD k ⟨0, 0⟩))) hk
    else b
  else b

/-- The checker's `pinAtQ` (over `ℚ`, in `Defs`) is `pinAt`. -/
theorem pinAtQ_eq (toMin : Bool) (f : Formula) (box0 : Array (Interval ℚ)) (k : ℕ)
    (b : Array (Interval ℚ)) :
    pinAtQ toMin f box0 k b = pinAt toMin f box0 k b :=
  by simp only [pinAtQ, pinAt, dirOkQ_eq, Englib.Interval.constQ_eq]

/-- Pin the inputs in the list, one after the other (slopes always computed on `box0`). -/
def pinAll (toMin : Bool) (f : Formula) (box0 : Array (Interval ℚ)) :
    List ℕ → Array (Interval ℚ) → Array (Interval ℚ)
  | [], b => b
  | k :: ks, b => pinAll toMin f box0 ks (pinAt toMin f box0 k b)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `pinAllQ` (over `ℚ`, in `Defs`) is `pinAll`. -/
theorem pinAllQ_eq (toMin : Bool) (f : Formula) (box0 : Array (Interval ℚ)) (a0 : List ℕ)
    (a1 : Array (Interval ℚ)) :
    pinAllQ toMin f box0 a0 a1 = pinAll toMin f box0 a0 a1 :=
  by induction a0 generalizing a1 <;> simp only [pinAllQ, pinAll, pinAtQ_eq, *]

/-- **The pinned box**: every input in which `f` keeps one slope sign on `box`, pinned at the end
where `f` is lowest (`toMin`) or highest. -/
def pinEnd (toMin : Bool) (f : Formula) (box : Array (Interval ℚ)) : Array (Interval ℚ) :=
  pinAll toMin f box (List.range box.size) box

/-- The checker's `pinEndQ` (over `ℚ`, in `Defs`) is `pinEnd`. -/
theorem pinEndQ_eq (toMin : Bool) (f : Formula) (box : Array (Interval ℚ)) :
    pinEndQ toMin f box = pinEnd toMin f box := by simp only [pinEndQ, pinEnd, pinAllQ_eq]

/-- `b` lies inside `box0`, range by range. -/
def Sub (b box0 : Array (Interval ℚ)) : Prop :=
  b.size = box0.size ∧ ∀ j (h : j < b.size) (h0 : j < box0.size) (r : ℝ),
    Interval.Mem r (toR b[j]) → Interval.Mem r (toR box0[j])

lemma sub_refl (b : Array (Interval ℚ)) : Sub b b := ⟨rfl, fun _ _ _ _ h => h⟩

lemma inBox_of_sub {b box0 : Array (Interval ℚ)} (h : Sub b box0) {x : ℕ → ℝ}
    (hx : InBox b x) : InBox box0 x := fun j hj =>
  h.2 j (h.1 ▸ hj) hj _ (hx j (h.1 ▸ hj))

/-- One pinning step keeps the invariant: a point of the box at least as far as `x`, inside
`box0`. -/
lemma pinAt_step {toMin : Bool} {f : Formula} {box0 b : Array (Interval ℚ)} (k : ℕ)
    (hsub : Sub b box0) {x : ℕ → ℝ} (hx0 : InBox box0 x) {x' : ℕ → ℝ} (hx' : InBox b x')
    (hle : AsFar toMin (eval x' f) (eval x f)) :
    Sub (pinAt toMin f box0 k b) box0 ∧ ∃ x'', InBox (pinAt toMin f box0 k b) x'' ∧
      AsFar toMin (eval x'' f) (eval x f) := by
  unfold pinAt
  by_cases hk : k < b.size
  swap
  · simp only [hk, ↓reduceDIte]
    exact ⟨hsub, x', hx', hle⟩
  simp only [hk, ↓reduceDIte]
  have hk0 : k < box0.size := hsub.1 ▸ hk
  have hx'0 : InBox box0 x' := inBox_of_sub hsub hx'
  -- The range of input `k` in `box0` is not empty: `x` is in it.
  have hI : ((box0[k].lo : ℚ) : ℝ) ≤ box0[k].hi := (hx0 k hk0).1.trans (hx0 k hk0).2
  -- Pinning input `k` at an end `v` of its range, where the formula is at least as far.
  have hg : box0.getD k ⟨0, 0⟩ = box0[k] := by simp [Array.getD, hk0]
  rw [hg]
  have pin : ∀ (up : Bool), dirOk up f box0 k = true →
      Sub (b.set k (Interval.const (pinVal toMin up box0[k])) hk) box0 ∧
      ∃ x'', InBox (b.set k (Interval.const (pinVal toMin up box0[k])) hk) x'' ∧
        AsFar toMin (eval x'' f) (eval x f) := by
    intro up hdir
    set v := pinVal toMin up box0[k] with hv
    have hvI : Interval.Mem (v : ℝ) (toR box0[k]) := by
      rw [hv]
      unfold pinVal
      split_ifs
      · exact ⟨le_rfl, hI⟩
      · exact ⟨hI, le_rfl⟩
    refine ⟨⟨by simp [hsub.1], fun j hj hj0 r hr => ?_⟩, Function.update x' k v, ?_, ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        simp only [Array.getElem_set_self] at hr
        have : r = v := le_antisymm (by simpa [toR, Interval.const] using hr.2)
          (by simpa [toR, Interval.const] using hr.1)
        rw [this]; exact hvI
      · simp only [Array.getElem_set, Ne.symm hjk, ite_false] at hr
        exact hsub.2 j (by simpa using hj) hj0 r hr
    · intro j hj
      by_cases hjk : j = k
      · subst hjk
        simp only [Array.getElem_set_self, Function.update_self]
        exact ⟨by simp [toR, Interval.const], by simp [toR, Interval.const]⟩
      · simp only [Array.getElem_set, Ne.symm hjk, ite_false, Function.update_of_ne hjk]
        exact hx' j (by simpa using hj)
    · -- `f` only rises or only falls in input `k`, so the pinned end is at least as far.
      refine asFar_trans ?_ hle
      have hxk : Interval.Mem (x' k) (toR box0[k]) := hx'0 k hk0
      have e0 : Function.update x' k (x' k) = x' := Function.update_eq_self k x'
      have hlo : Interval.Mem ((box0[k].lo : ℚ) : ℝ) (toR box0[k]) := ⟨le_rfl, hI⟩
      have hhi : Interval.Mem ((box0[k].hi : ℚ) : ℝ) (toR box0[k]) := ⟨hI, le_rfl⟩
      cases up <;> cases toMin <;> simp only [AsFar, pinVal, hv, Bool.false_eq_true,
        Bool.true_eq_false, ite_false, ite_true] at hdir ⊢
      · -- falling, upper limit: low end
        have := dirOk_spec hdir hk0 hx'0 hlo hxk hxk.1
        simpa [e0] using this
      · -- falling, lower limit: high end
        have := dirOk_spec hdir hk0 hx'0 hxk hhi hxk.2
        simpa [e0] using this
      · -- rising, upper limit: high end
        have := dirOk_spec hdir hk0 hx'0 hxk hhi hxk.2
        simpa [e0] using this
      · -- rising, lower limit: low end
        have := dirOk_spec hdir hk0 hx'0 hlo hxk hxk.1
        simpa [e0] using this
  by_cases h1 : dirOk true f box0 k = true
  · simp only [h1, ↓reduceIte]
    exact pin true h1
  by_cases h2 : dirOk false f box0 k = true
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
    exact pin false h2
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
  exact ⟨hsub, x', hx', hle⟩

lemma pinAll_spec {toMin : Bool} {f : Formula} {box0 : Array (Interval ℚ)} {x : ℕ → ℝ}
    (hx0 : InBox box0 x) : ∀ (ks : List ℕ) (b : Array (Interval ℚ)), Sub b box0 →
      ∀ x', InBox b x' → AsFar toMin (eval x' f) (eval x f) →
      ∃ x'', InBox (pinAll toMin f box0 ks b) x'' ∧ AsFar toMin (eval x'' f) (eval x f)
  | [], b, _, x', hx', hle => ⟨x', hx', hle⟩
  | k :: ks, b, hsub, x', hx', hle => by
    obtain ⟨hsub', x'', hx'', hle'⟩ := pinAt_step k hsub hx0 hx' hle
    exact pinAll_spec hx0 ks _ hsub' x'' hx'' hle'

/-- **For every point of the box there is a point of the pinned box where the formula is at least
as low** (`toMin`) **or as high.** -/
theorem exists_pinned (toMin : Bool) (f : Formula) {box : Array (Interval ℚ)} {x : ℕ → ℝ}
    (hx : InBox box x) :
    ∃ x', InBox (pinEnd toMin f box) x' ∧ AsFar toMin (eval x' f) (eval x f) :=
  pinAll_spec hx _ box (sub_refl box) x hx (by cases toMin <;> simp [AsFar])

/-- The check of one limit on a box, from the best range: the limit `lim` is below the range
(`toMin`) or above it. -/
def sideOk (toMin : Bool) (f : Formula) (lim : ℚ) (box : Array (Interval ℚ)) : Bool :=
  match encloseBest box f with
  | some I => if toMin then decide (lim ≤ I.lo) else decide (I.hi ≤ lim)
  | none => false

/-- The checker's `sideOkQ` (over `ℚ`, in `Defs`) is `sideOk`. -/
theorem sideOkQ_eq (toMin : Bool) (f : Formula) (lim : ℚ) (box : Array (Interval ℚ)) :
    sideOkQ toMin f lim box = sideOk toMin f lim box :=
  by simp only [sideOkQ, sideOk, Englib.Formula.encloseBestQ_eq]; rfl

lemma side_of_sideOk {toMin : Bool} {f : Formula} {lim : ℚ} {box : Array (Interval ℚ)}
    (h : sideOk toMin f lim box = true) {x : ℕ → ℝ} (hx : InBox box x) :
    AsFar toMin (lim : ℝ) (eval x f) := by
  unfold sideOk at h
  split at h
  · rename_i I hI
    have hm := mem_encloseBest hI hx
    have h1 : ((I.lo : ℚ) : ℝ) ≤ eval x f := hm.1
    have h2 : eval x f ≤ ((I.hi : ℚ) : ℝ) := hm.2
    cases toMin <;> simp only [AsFar, Bool.false_eq_true, ite_false, ite_true,
      decide_eq_true_eq] at h ⊢
    · exact h2.trans (by exact_mod_cast h)
    · exact (show (lim : ℝ) ≤ I.lo by exact_mod_cast h).trans h1
  · exact absurd h (by simp)

/-- The check of one limit, cutting the pinned box in two at most `d` times deep. -/
def checkSide (toMin : Bool) (f : Formula) (lim : ℚ) : ℕ → Array (Interval ℚ) → Bool
  | 0, box => sideOk toMin f lim (pinEnd toMin f box)
  | d + 1, box =>
    let b := pinEnd toMin f box
    sideOk toMin f lim b ||
      (if h : splitIndex f b < b.size then
        checkSide toMin f lim d (b.set (splitIndex f b) (halves b[splitIndex f b]).1 h) &&
          checkSide toMin f lim d (b.set (splitIndex f b) (halves b[splitIndex f b]).2 h)
      else false)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `checkSideQ` (over `ℚ`, in `Defs`) is `checkSide`. -/
theorem checkSideQ_eq (toMin : Bool) (f : Formula) (lim : ℚ) (a0 : ℕ) (a1 : Array (Interval ℚ)) :
    checkSideQ toMin f lim a0 a1 = checkSide toMin f lim a0 a1 := by
  induction a0 generalizing a1 <;>
    simp only [checkSideQ, checkSide, sideOkQ_eq, pinEndQ_eq, Englib.Formula.splitIndexQ_eq, *]

theorem side_of_checkSide {toMin : Bool} {f : Formula} {lim : ℚ} :
    ∀ (d : ℕ) {box : Array (Interval ℚ)}, checkSide toMin f lim d box = true →
      ∀ {x : ℕ → ℝ}, InBox box x → AsFar toMin (lim : ℝ) (eval x f)
  | 0, box, h, x, hx => by
    obtain ⟨x', hx', hle⟩ := exists_pinned toMin f hx
    exact asFar_trans (side_of_sideOk h hx') hle
  | d + 1, box, h, x, hx => by
    obtain ⟨x', hx', hle⟩ := exists_pinned toMin f hx
    refine asFar_trans ?_ hle
    simp only [checkSide, Bool.or_eq_true] at h
    rcases h with h | h
    · exact side_of_sideOk h hx'
    · split_ifs at h with hw
      · simp only [Bool.and_eq_true] at h
        rcases mem_halves (hx' _ hw) with hm | hm
        · exact side_of_checkSide d h.1 (inBox_set hx' hw hm)
        · exact side_of_checkSide d h.2 (inBox_set hx' hw hm)

/-- **The check with pinning**: each given limit is checked on its own, with inputs pinned and
the box cut at most `d` times deep. -/
def checkPinned (f : Formula) (low high : Option ℚ) (d : ℕ) (box : Array (Interval ℚ)) : Bool :=
  (match low with
    | some l => checkSide true f l d box
    | none => true) &&
  (match high with
    | some u => checkSide false f u d box
    | none => true)

/-- The checker's `checkPinnedQ` (over `ℚ`, in `Defs`) is `checkPinned`. -/
theorem checkPinnedQ_eq (f : Formula) (low high : Option ℚ) (d : ℕ) (box : Array (Interval ℚ)) :
    checkPinnedQ f low high d box = checkPinned f low high d box :=
  by simp only [checkPinnedQ, checkPinned, checkSideQ_eq]; rfl

/-- **If the check passes, every value in the box is within the limits.** -/
theorem holds_of_checkPinned {f : Formula} {low high : Option ℚ} {d : ℕ}
    {box : Array (Interval ℚ)} (h : checkPinned f low high d box = true) {x : ℕ → ℝ}
    (hx : InBox box x) : Holds low high (eval x f) := by
  simp only [checkPinned, Bool.and_eq_true] at h
  obtain ⟨hl, hh⟩ := h
  constructor
  · intro l hlj
    rw [Option.mem_def] at hlj
    subst hlj
    simpa [AsFar] using side_of_checkSide d hl hx
  · intro u huj
    rw [Option.mem_def] at huj
    subst huj
    simpa [AsFar] using side_of_checkSide d hh hx

end Formula

end Englib
