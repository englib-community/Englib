/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.MeanValue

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

## Main definitions

* `Formula.pinEnd`: the box with every input of one-signed slope pinned at the right end.
* `Formula.checkSide`, `Formula.checkPinned`: the checks, with cutting.

## Main statements

* `Formula.exists_pinned`: **for every point of the box there is a point of the pinned box where
  the formula is at least as low (or as high)**.
* `Formula.holds_of_checkPinned`: **if the check passes, every value in the box is within the
  limits**.

## Tags

interval arithmetic, monotonicity, branch and bound, global optimisation
-/

namespace Englib

namespace Formula

/-- `a` is at least as far towards the side being checked as `b`: `a ≤ b` when checking a lower
limit (`toMin`), `b ≤ a` when checking an upper one. -/
def AsFar (toMin : Bool) (a b : ℝ) : Prop := if toMin then a ≤ b else b ≤ a

lemma asFar_trans {toMin : Bool} {a b c : ℝ} (h1 : AsFar toMin a b) (h2 : AsFar toMin b c) :
    AsFar toMin a c := by
  cases toMin <;> simp only [AsFar, Bool.false_eq_true, ite_false, ite_true] at * <;> linarith

/-- The end of the range `I` where an input is pinned: for a rising formula (`up`) the low end
when checking a lower limit, the high end when checking an upper one; the other way round for a
falling formula. -/
def pinVal (toMin up : Bool) (I : Interval ℚ) : ℚ := if toMin = up then I.lo else I.hi

/-- Pin input `k` of `b` if the slope of `f` in `k` on the box `box0` keeps one sign. -/
def pinAt (toMin : Bool) (f : Formula) (box0 : Array (Interval ℚ)) (k : ℕ)
    (b : Array (Interval ℚ)) : Array (Interval ℚ) :=
  if hk : k < b.size then
    match slope box0 k f with
    | some S =>
      if 0 ≤ S.lo then
        b.set k (Interval.const (pinVal toMin true (box0.getD k ⟨0, 0⟩))) hk
      else if S.hi ≤ 0 then
        b.set k (Interval.const (pinVal toMin false (box0.getD k ⟨0, 0⟩))) hk
      else b
    | none => b
  else b

/-- Pin the inputs in the list, one after the other (slopes always computed on `box0`). -/
def pinAll (toMin : Bool) (f : Formula) (box0 : Array (Interval ℚ)) :
    List ℕ → Array (Interval ℚ) → Array (Interval ℚ)
  | [], b => b
  | k :: ks, b => pinAll toMin f box0 ks (pinAt toMin f box0 k b)

/-- **The pinned box**: every input in which `f` keeps one slope sign on `box`, pinned at the end
where `f` is lowest (`toMin`) or highest. -/
def pinEnd (toMin : Bool) (f : Formula) (box : Array (Interval ℚ)) : Array (Interval ℚ) :=
  pinAll toMin f box (List.range box.size) box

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
  split_ifs with hk
  swap
  · exact ⟨hsub, x', hx', hle⟩
  have hk0 : k < box0.size := hsub.1 ▸ hk
  have hx'0 : InBox box0 x' := inBox_of_sub hsub hx'
  -- The range of input `k` in `box0` is not empty: `x` is in it.
  have hI : ((box0[k].lo : ℚ) : ℝ) ≤ box0[k].hi := (hx0 k hk0).1.trans (hx0 k hk0).2
  -- Pinning input `k` at an end `v` of its range, where the formula is at least as far.
  have pin : ∀ (up : Bool) (S : Interval ℚ), slope box0 k f = some S →
      (if up then 0 ≤ S.lo else S.hi ≤ 0) →
      Sub (b.set k (Interval.const (pinVal toMin up box0[k])) hk) box0 ∧
      ∃ x'', InBox (b.set k (Interval.const (pinVal toMin up box0[k])) hk) x'' ∧
        AsFar toMin (eval x'' f) (eval x f) := by
    intro up S hS hsign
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
    · -- The slope between `x'` and the pinned point.
      have hs : InBox box0 (Function.update x' k (x' k)) := by
        rw [Function.update_eq_self]; exact hx'0
      have ht : InBox box0 (Function.update x' k v) := inBox_update_self hs hk0 hvI
      obtain ⟨σ, hσ, e⟩ := slope_mem hs ht f hS
      rw [Function.update_eq_self] at e
      refine asFar_trans ?_ hle
      have hxk := hx'0 k hk0
      have h1 : ((box0[k].lo : ℚ) : ℝ) ≤ x' k := hxk.1
      have h2 : x' k ≤ ((box0[k].hi : ℚ) : ℝ) := hxk.2
      have hσ1 : ((S.lo : ℚ) : ℝ) ≤ σ := hσ.1
      have hσ2 : σ ≤ ((S.hi : ℚ) : ℝ) := hσ.2
      cases up <;> cases toMin <;>
        simp only [AsFar, pinVal, hv, Bool.false_eq_true, Bool.true_eq_false, ite_false,
          ite_true] at hsign e ⊢
      · -- falling, upper limit: low end
        have : (S.hi : ℝ) ≤ 0 := by exact_mod_cast hsign
        nlinarith
      · -- falling, lower limit: high end
        have : (S.hi : ℝ) ≤ 0 := by exact_mod_cast hsign
        nlinarith
      · -- rising, upper limit: high end
        have : (0 : ℝ) ≤ S.lo := by exact_mod_cast hsign
        nlinarith
      · -- rising, lower limit: low end
        have : (0 : ℝ) ≤ S.lo := by exact_mod_cast hsign
        nlinarith
  split
  · rename_i S hS
    split_ifs with h1 h2
    · exact pin true S hS (by simpa using h1)
    · exact pin false S hS (by simpa using h2)
    · exact ⟨hsub, x', hx', hle⟩
  · exact ⟨hsub, x', hx', hle⟩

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
