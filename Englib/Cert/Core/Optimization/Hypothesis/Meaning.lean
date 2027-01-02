/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.Hypothesis
public import Englib.Cert.Core.Optimization.Conflict.Meaning

/-!
# Hypothesis tests: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHypothesisTest.rejected_sound`: a rejected hypothesis is false wherever the
  measures hold.
* `Cert.forced_within`: the bounds that fixed multipliers give are at most `spread` apart, so a
  departure larger than that is rejected whatever the readings.
* `Cert.VerifiedHypothesisTest.blind_sound`: a blind hypothesis can be off by any amount.
-/

@[expose] public section

open Englib.Cert Englib.LinearRange

namespace Englib.Cert

/-- The lower bound that `forced` gives holds wherever the rows used are met. -/
lemma forced_low {rows : Array Row} {c : Terms} {l : List (Nat × Rat)} {b : Rat}
    (h : (forced rows c l).1 = some b) (x : Nat → Rat) (hx : ∀ p ∈ l, RowMet rows x p.1) :
    b ≤ value x c := by
  simp only [forced] at h
  split at h
  next ts s hc =>
    split at h
    next hz =>
      have h0 := cancels_sound x hz
      rw [value_append, value_negate] at h0
      have := combine_sound x rows l ts s hc hx
      rw [Option.some.injEq] at h
      linarith
    next => simp at h
  next => simp at h

/-- The upper bound that `forced` gives holds wherever the rows used are met. -/
lemma forced_high {rows : Array Row} {c : Terms} {l : List (Nat × Rat)} {b : Rat}
    (h : (forced rows c l).2 = some b) (x : Nat → Rat) (hx : ∀ p ∈ l, RowMet rows x p.1) :
    value x c ≤ b := by
  simp only [forced] at h
  split at h
  next ts s hc =>
    split at h
    next hz =>
      have h0 := cancels_sound x hz
      rw [value_append] at h0
      have := combine_sound x rows (negate l) ts s hc fun p hp r hr => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hx q hq r hr
      rw [Option.some.injEq] at h
      linarith
    next => simp at h
  next => simp at h

/-- **A rejected hypothesis is false**: wherever the measures are met, the expression of the
hypothesis is outside its limits. -/
theorem VerifiedHypothesisTest.rejected_sound (W : VerifiedHypothesisTest) {t : Hypothesis}
    (ht : t ∈ W.tests) (hr : t.rejection.isSome = true) (x : Nat → Rat)
    (hx : ∀ i, W.supposed.contains i = false → RowMet W.rows x i) :
    t.tested.admits (value x t.tested.terms) = false := by
  have h := W.valid t ht
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hr
  rw [Hypothesis.ok, hl] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, ⟨⟨hm, href⟩, _⟩⟩, _⟩, _⟩ := h
  have hmet : ∀ p ∈ l, RowMet W.rows x p.1 := fun p hp =>
    hx p.1 (by simpa using List.all_eq_true.mp hm p hp)
  rw [refutes, Bool.or_eq_true] at href
  rw [Row.admits, Bool.and_eq_false_iff]
  rcases href with href | href
  · right
    split at href
    next lo hi hlo hhi =>
      rw [hhi]
      have := forced_low hlo x hmet
      exact decide_eq_false (not_le.mpr (lt_of_lt_of_le (of_decide_eq_true href) this))
    next => simp at href
  · left
    split at href
    next hi lo hhi hlo =>
      rw [hlo]
      have := forced_high hhi x hmet
      exact decide_eq_false (not_le.mpr (lt_of_le_of_lt this (of_decide_eq_true href)))
    next => simp at href

/-- The two sums of the limits that fixed multipliers use differ by `spread`. -/
lemma combine_spread (rows : Array Row) (l : List (Nat × Rat)) (a b : Terms) (s t w : Rat)
    (h1 : combine rows l = some (a, s)) (h2 : combine rows (negate l) = some (b, t))
    (hw : spread rows l = some w) : -t - s = w := by
  induction l generalizing a b s t w with
  | nil =>
    simp only [negate, List.map_nil, combine, spread, Option.some.injEq, Prod.mk.injEq] at h1 h2 hw
    rw [← h1.2, ← h2.2, ← hw]; ring
  | cons p l ih =>
    obtain ⟨i, y⟩ := p
    simp only [negate, List.map_cons, combine, spread] at h1 h2 hw
    cases hr : rows[i]? with
    | none => simp [hr] at h1
    | some r =>
      simp only [hr] at h1 h2 hw
      split at h1
      next bb ts s' hs hc =>
        split at h2
        next bb' ts' t' hs' hc' =>
          split at hw
          next lo hi w' hlo hhi hsp =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2 hw
            have e := ih ts ts' s' t' w' hc hc' hsp
            have side : -(-y * bb') - y * bb = (if y < 0 then -y else y) * (hi - lo) := by
              unfold Row.side at hs hs'
              rcases lt_trichotomy y 0 with hy | hy | hy
              · rw [ite_eq_right (not_le.mpr hy), hhi, Option.some.injEq] at hs
                rw [ite_eq_left (by linarith), hlo, Option.some.injEq] at hs'
                rw [ite_eq_left hy, ← hs, ← hs']; ring
              · subst hy; simp
              · rw [ite_eq_left hy.le, hlo, Option.some.injEq] at hs
                rw [ite_eq_right (by linarith), hhi, Option.some.injEq] at hs'
                rw [ite_eq_right (not_lt.mpr hy.le), ← hs, ← hs']; ring
            rw [← h1.2, ← h2.2, ← hw, ← side, ← e]; ring
          next => simp at hw
        next => simp at h2
      next => simp at h1

/-- **What cannot pass unseen.** The two bounds that the multipliers give are `spread` apart, and
hold wherever the rows are met. So when the true value is more than `spread` above a limit `h`,
the lower bound is above `h`, and likewise below, whatever the readings within their limits. -/
theorem forced_within {rows : Array Row} {c : Terms} {l : List (Nat × Rat)} {lo hi w : Rat}
    (hlo : (forced rows c l).1 = some lo) (hhi : (forced rows c l).2 = some hi)
    (hw : spread rows l = some w) (x : Nat → Rat) (hx : ∀ p ∈ l, RowMet rows x p.1) :
    (∀ h, h + w < value x c → h < lo) ∧ (∀ h, value x c < h - w → hi < h) := by
  have hwidth : hi - lo = w := by
    simp only [forced] at hlo hhi
    split at hlo
    next a s h1 =>
      split at hlo
      next =>
        split at hhi
        next b t h2 =>
          split at hhi
          next =>
            rw [Option.some.injEq] at hlo hhi
            rw [← hlo, ← hhi]
            exact combine_spread rows l a b s t w h1 h2 hw
          next => simp at hhi
        next => simp at hhi
      next => simp at hlo
    next => simp at hlo
  have h1 := forced_low hlo x hx
  have h2 := forced_high hhi x hx
  exact ⟨fun h hh => by linarith, fun h hh => by linarith⟩

lemma value_move (x d : Nat → Rat) (k : Rat) (ts : Terms) :
    value (fun j => x j + k * d j) ts = value x ts + k * value d ts := by
  induction ts with
  | nil => simp [value]
  | cons t ts ih => simp only [value, ih]; ring

/-- **A blind hypothesis can be off by any amount.** From any values of the unknowns, there are
others with the same value of every measure and with the expression of the hypothesis at any
value one likes. -/
theorem VerifiedHypothesisTest.blind_sound (W : VerifiedHypothesisTest) {t : Hypothesis}
    (ht : t ∈ W.tests) (hb : t.blind.isSome = true) (x : Nat → Rat) (v : Rat) :
    ∃ y : Nat → Rat, value y t.tested.terms = v ∧
      ∀ i, W.supposed.contains i = false → ∀ r, W.rows[i]? = some r →
        value y r.terms = value x r.terms := by
  have h := W.valid t ht
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hb
  rw [Hypothesis.ok, hd] at h
  simp only [Bool.and_eq_true] at h
  have hu := h.2
  rw [unseen, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨hne, hall⟩ := hu
  set k := (v - value x t.tested.terms) / value (sparsePoint d) t.tested.terms with hk
  refine ⟨fun j => x j + k * sparsePoint d j, ?_, fun i hi r hr => ?_⟩
  · rw [value_move, hk, div_mul_cancel₀ _ hne]; ring
  · have hsize : i < W.rows.size := (Array.getElem?_eq_some_iff.mp hr).1
    have := List.all_eq_true.mp hall i (List.mem_range.mpr hsize)
    rw [hi, hr, Bool.false_or, beq_iff_eq] at this
    rw [value_move, this, mul_zero, add_zero]

end Englib.Cert
