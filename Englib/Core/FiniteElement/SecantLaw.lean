/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.SecantLaw.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Materials that answer less and less, or more and more

Magnetic steel is the usual example: the field strength `H` needed for a flux density `B` is
`ν(B²) B`, and the reluctivity `ν` grows many times when the steel saturates. Other examples are the
flow through a porous bed at high speed and a conductor whose conductivity depends on the field.

The model (`SecantLaw`): for a slope `g` (a vector), the flux is `ν(|g|²) g`. The coefficient `ν` is
given by points, as a function of `s = |g|²`: linear in `s` between two points, constant after
the last one. So it is an exact fraction whenever the slope is one.

Two properties are checked with fractions and proved for all real slopes:
* `rises`: the flux always grows with the slope, at least `m` times as fast;
* `strongAt`: **from one given slope `q`, the flux changes at least `m` times as fast as the slope,
  for every other slope `p`**: `(ν(|p|²) p − ν(|q|²) q) · (p − q) ≥ m |p − q|²` (`strong`). Where
  the steel is saturated this `m` can be much larger than the smallest one on the whole curve, and
  the bound on the error of a computed field is then much sharper.

The energy per volume is `W(s) = ½ ∫₀ˢ ν` (`energy`, an exact fraction). It lies above its tangent
at `q`, by at least `m/2 |p − q|²` (`energy_above`).

What is not modelled: hysteresis, a material that is not the same in all directions, losses, and
whether the points given are right for a real material.

## Main definitions

* `SecantLaw`, `SecantLaw.val`, `SecantLaw.energy`, `SecantLaw.rises`, `SecantLaw.strongAt`.

## Main statements

* `SecantLaw.strong`, `SecantLaw.energy_above`.

## Summary

- Contents: materials whose coefficient depends on the slope, such as saturating steel
- Results: **how fast the flux of such a material must change**, checked at the points of its curve
  and proved for every slope
-/

@[expose] public section

open Set

namespace Englib

namespace SecantLaw

/-! ### The curve for real numbers -/

/-- `valFrom` for real numbers. -/
noncomputable def valR (s0 v0 : ℝ) : List (ℚ × ℚ) → ℝ → ℝ
  | [], _ => v0
  | (s1, v1) :: L, s =>
    if s ≤ s1 then v0 + (v1 - v0) / (s1 - s0) * (s - s0) else valR s1 v1 L s

lemma valR_cast : ∀ (L : List (ℚ × ℚ)) (s0 v0 s : ℚ), valR s0 v0 L s = (valFrom s0 v0 L s : ℝ)
  | [], _, _, _ => rfl
  | (s1, v1) :: L, s0, v0, s => by
    simp only [valR, valFrom, Rat.cast_le, valR_cast L]
    split_ifs <;> push_cast <;> rfl

/-- The coefficient on a piece of the curve. -/
lemma valR_start : ∀ {L : List (ℚ × ℚ)} {m s0 v0 : ℚ}, risesFrom m s0 v0 L = true →
    valR s0 v0 L s0 = v0
  | [], _, _, _, _ => rfl
  | (s1, v1) :: L, m, s0, v0, h => by
    simp only [risesFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have : (s0 : ℝ) ≤ s1 := by exact_mod_cast h.1.1.2.le
    simp [valR, this]

/-- Points with growing `s`. -/
def Grow (s0 : ℚ) : List (ℚ × ℚ) → Prop
  | [] => True
  | (s1, _) :: L => s0 < s1 ∧ Grow s1 L

lemma grow_of_rises : ∀ {L : List (ℚ × ℚ)} {m s0 v0 : ℚ}, risesFrom m s0 v0 L = true → Grow s0 L
  | [], _, _, _, _ => trivial
  | (s1, v1) :: L, m, s0, v0, h => by
    simp only [risesFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, grow_of_rises h.2⟩

lemma valR_first {L : List (ℚ × ℚ)} {s0 : ℚ} (v0 : ℚ) (h : Grow s0 L) : valR s0 v0 L s0 = v0 := by
  cases L with
  | nil => rfl
  | cons p L =>
    have : (s0 : ℝ) ≤ p.1 := by exact_mod_cast h.1.le
    simp [valR, this]

lemma valR_continuous : ∀ {L : List (ℚ × ℚ)} {s0 : ℚ} (v0 : ℚ), Grow s0 L →
    Continuous (valR s0 v0 L)
  | [], _, _, _ => continuous_const
  | (s1, v1) :: L, s0, v0, h => by
    have hp : (s1 : ℝ) - s0 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.1.ne')
    refine Continuous.if_le (by fun_prop) (valR_continuous v1 h.2) continuous_id continuous_const ?_
    rintro x rfl
    rw [valR_first v1 h.2]
    field_simp
    ring

/-- On a piece of the curve, the coefficient is between its values at the ends. -/
lemma piece_le {s0 s1 v0 v1 s V : ℝ} (h : s0 < s1) (hs0 : s0 ≤ s) (hs1 : s ≤ s1) (h0 : v0 ≤ V)
    (h1 : v1 ≤ V) : v0 + (v1 - v0) / (s1 - s0) * (s - s0) ≤ V := by
  have hp : 0 < s1 - s0 := sub_pos.2 h
  have e : v0 + (v1 - v0) / (s1 - s0) * (s - s0) =
      (v0 * (s1 - s) + v1 * (s - s0)) / (s1 - s0) := by field_simp; ring
  rw [e, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right h0 (sub_nonneg.2 hs1),
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hs0)]

lemma le_piece {s0 s1 v0 v1 s V : ℝ} (h : s0 < s1) (hs0 : s0 ≤ s) (hs1 : s ≤ s1) (h0 : V ≤ v0)
    (h1 : V ≤ v1) : V ≤ v0 + (v1 - v0) / (s1 - s0) * (s - s0) := by
  have := piece_le h hs0 hs1 (neg_le_neg h0) (neg_le_neg h1)
  have e : -v0 + (-v1 - -v0) / (s1 - s0) * (s - s0) =
      -(v0 + (v1 - v0) / (s1 - s0) * (s - s0)) := by ring
  rw [e] at this
  linarith

/-- The flux less `m` times the slope, for a slope of size `√s`. -/
noncomputable def gap (m : ℝ) (v : ℝ) (s : ℝ) : ℝ := (v - m) * √s

/-- **On a piece that rises, the flux less `m` times the slope grows.** -/
lemma gap_rise {m s0 v0 s1 v1 : ℚ} (h : rise m s0 v0 s1 v1 = true) (h01 : s0 < s1) (h0 : 0 ≤ s0)
    {s s' : ℝ} (hs : (s0 : ℝ) ≤ s) (hss : s ≤ s') (hs' : s' ≤ s1) :
    gap m (v0 + (v1 - v0) / (s1 - s0) * (s - s0)) s ≤
      gap m (v0 + (v1 - v0) / (s1 - s0) * (s' - s0)) s' := by
  simp only [rise, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : (0 : ℝ) < s1 - s0 := sub_pos.2 (by exact_mod_cast h01)
  have r0 : (m : ℝ) ≤ v0 + 2 * ((v1 - v0) / (s1 - s0)) * s0 := by exact_mod_cast h.1
  have r1 : (m : ℝ) ≤ v1 + 2 * ((v1 - v0) / (s1 - s0)) * s1 := by exact_mod_cast h.2
  have h0' : (0 : ℝ) ≤ s0 := by exact_mod_cast h0
  set b : ℝ := (v1 - v0) / (s1 - s0) with hb
  have hv1 : (v1 : ℝ) = v0 + b * (s1 - s0) := by rw [hb]; field_simp; ring
  rw [hv1] at r1
  have hs0 : 0 ≤ s := h0'.trans hs
  have hs0' : 0 ≤ s' := hs0.trans hss
  set x := √s
  set y := √s'
  have hx : x ^ 2 = s := Real.sq_sqrt hs0
  have hy : y ^ 2 = s' := Real.sq_sqrt hs0'
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have xy : x ≤ y := Real.sqrt_le_sqrt hss
  -- The mean of `x²`, `x y` and `y²` lies between the ends of the piece.
  set z := (x ^ 2 + x * y + y ^ 2) / 3 with hz
  have z0 : (s0 : ℝ) ≤ z := by nlinarith [mul_le_mul_of_nonneg_left xy x0]
  have z1 : z ≤ s1 := by nlinarith [mul_le_mul_of_nonneg_right xy (x0.trans xy)]
  have key : 0 ≤ (v0 - b * s0 - m) + 3 * b * z := by
    have h1 : 0 ≤ ((v0 + 2 * b * s0 - m) * (s1 - z) +
        (v0 + b * (s1 - s0) + 2 * b * s1 - m) * (z - s0)) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    have h2 : ((v0 + 2 * b * s0 - m) * (s1 - z) +
        (v0 + b * (s1 - s0) + 2 * b * s1 - m) * (z - s0)) =
          ((v0 - b * s0 - m) + 3 * b * z) * (s1 - s0) := by ring
    rw [h2] at h1
    exact nonneg_of_mul_nonneg_left h1 hp
  have e : gap m (v0 + b * (s' - s0)) s' - gap m (v0 + b * (s - s0)) s =
      (y - x) * ((v0 - b * s0 - m) + 3 * b * z) := by
    simp only [gap]
    change (v0 + b * (s' - s0) - m) * y - (v0 + b * (s - s0) - m) * x = _
    rw [← hx, ← hy, hz]; ring
  have := mul_nonneg (sub_nonneg.2 xy) key
  linarith

lemma gap_mono_left {m v s s' : ℝ} (hv : m ≤ v) (h : s ≤ s') : gap m v s ≤ gap m v s' :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (sub_nonneg.2 hv)

lemma gap_mono_right {m v v' s : ℝ} (hv : v ≤ v') : gap m v s ≤ gap m v' s :=
  mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-! ### A curve that rises -/

/-- The coefficient of a curve that rises is at least `m`. -/
lemma le_valR : ∀ {L : List (ℚ × ℚ)} {m s0 v0 : ℚ}, risesFrom m s0 v0 L = true →
    ∀ {s : ℝ}, s0 ≤ s → (m : ℝ) ≤ valR s0 v0 L s
  | [], _, _, _, h, _, _ => by
    simp only [risesFrom, decide_eq_true_eq] at h
    simp only [valR]
    exact_mod_cast h
  | (s1, v1) :: L, m, s0, v0, h, s, hs => by
    have hg := grow_of_rises h
    simp only [risesFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 : (m : ℝ) ≤ v0 := by exact_mod_cast h.1.1.1
    simp only [valR]
    split_ifs with h1
    · refine le_piece (by exact_mod_cast hg.1) hs h1 h0 ?_
      have := le_valR h.2 (le_refl (s1 : ℝ))
      rwa [valR_first v1 hg.2] at this
    · exact le_valR h.2 (not_le.1 h1).le

/-- **The flux less `m` times the slope grows along the whole curve.** -/
lemma gap_rises : ∀ {L : List (ℚ × ℚ)} {m s0 v0 : ℚ}, risesFrom m s0 v0 L = true → 0 ≤ s0 →
    ∀ {s s' : ℝ}, s0 ≤ s → s ≤ s' → gap m (valR s0 v0 L s) s ≤ gap m (valR s0 v0 L s') s'
  | [], _, _, _, h, _, _, _, _, hss => by
    simp only [risesFrom, decide_eq_true_eq] at h
    simp only [valR]
    exact gap_mono_left (by exact_mod_cast h) hss
  | (s1, v1) :: L, m, s0, v0, h, h0, s, s', hs, hss => by
    have hg := grow_of_rises h
    simp only [risesFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : 0 ≤ s1 := h0.trans hg.1.le
    have hp : (s1 : ℝ) - s0 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hg.1.ne')
    have at1 : (v0 : ℝ) + (v1 - v0) / (s1 - s0) * (s1 - s0) = valR s1 v1 L s1 := by
      rw [valR_first v1 hg.2]; field_simp; ring
    simp only [valR]
    split_ifs with a b b
    · exact gap_rise h.1.2 hg.1 h0 hs hss b
    · refine (gap_rise h.1.2 hg.1 h0 hs a le_rfl).trans ?_
      rw [at1]
      exact gap_rises h.2 h1 le_rfl (not_le.1 b).le
    · exact absurd (hss.trans b) a
    · exact gap_rises h.2 h1 (not_le.1 a).le hss

/-! ### Seen from one slope -/

lemma grow_of_strong : ∀ {L : List (ℚ × ℚ)} {m t vt s0 v0 : ℚ},
    strongFrom m t vt s0 v0 L = true → Grow s0 L
  | [], _, _, _, _, _, _ => trivial
  | (s1, v1) :: L, _, _, _, _, _, h => by
    simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, grow_of_strong h.2⟩

/-- Above `t`: the flux less `m` times the slope stays at least what it is at `t`. -/
lemma gap_above : ∀ {L : List (ℚ × ℚ)} {m t vt s0 v0 : ℚ}, strongFrom m t vt s0 v0 L = true →
    m ≤ vt → 0 ≤ s0 → t ≤ s0 → gap m vt t ≤ gap m v0 s0 →
    ∀ {s : ℝ}, s0 ≤ s → gap m vt t ≤ gap m (valR s0 v0 L s) s
  | [], _, _, _, _, _, h, _, _, _, hg, _, hs => by
    simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [valR]
    exact hg.trans (gap_mono_left (by exact_mod_cast h.1) hs)
  | (s1, v1) :: L, m, t, vt, s0, v0, h, hm, h0, ht, hg, s, hs => by
    simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨h01, _⟩, hp⟩, hL⟩ := h
    have h01' : (s0 : ℝ) < s1 := by exact_mod_cast h01
    have piece : ∀ {x : ℝ}, s0 ≤ x → x ≤ s1 →
        gap m vt t ≤ gap m (v0 + (v1 - v0) / (s1 - s0) * (x - s0)) x := by
      intro x hx hx1
      rcases hp with hr | hr
      · refine hg.trans ?_
        have := gap_rise hr h01 h0 le_rfl hx hx1
        simpa using this
      · rw [ite_eq_right (not_le.2 (ht.trans_lt h01)), ite_eq_left ht] at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        exact (gap_mono_left (by exact_mod_cast hm)
          ((by exact_mod_cast ht : (t : ℝ) ≤ s0).trans hx)).trans (gap_mono_right
            (le_piece h01' hx hx1 (by exact_mod_cast hr.1) (by exact_mod_cast hr.2)))
    simp only [valR]
    split_ifs with h1
    · exact piece hs h1
    · refine gap_above hL hm (h0.trans h01.le) (ht.trans h01.le) ?_ (not_le.1 h1).le
      have := piece h01'.le le_rfl
      have hp : (s1 : ℝ) - s0 ≠ 0 := sub_ne_zero.2 h01'.ne'
      rwa [show (v0 : ℝ) + (v1 - v0) / (s1 - s0) * (s1 - s0) = v1 by field_simp; ring] at this

/-- **Seen from `t`**: the flux less `m` times the slope is at most what it is at `t` below `t`, and
at least that above. -/
lemma gap_strong : ∀ {L : List (ℚ × ℚ)} {m t vt s0 v0 : ℚ}, strongFrom m t vt s0 v0 L = true →
    m ≤ vt → 0 ≤ s0 → s0 ≤ t → valFrom s0 v0 L t = vt →
    ∀ {s : ℝ}, s0 ≤ s → (s ≤ t → gap m (valR s0 v0 L s) s ≤ gap m vt t) ∧
      (t ≤ s → gap m vt t ≤ gap m (valR s0 v0 L s) s)
  | [], m, t, vt, s0, v0, h, hm, h0, ht, hv, s, hs => by
    simp only [valFrom] at hv
    subst hv
    have hm : (m : ℝ) ≤ v0 := by exact_mod_cast hm
    exact ⟨fun h => gap_mono_left hm h, fun h => gap_mono_left hm h⟩
  | (s1, v1) :: L, m, t, vt, s0, v0, h, hm, h0, ht, hv, s, hs => by
    simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨h01, _⟩, hp⟩, hL⟩ := h
    have h01' : (s0 : ℝ) < s1 := by exact_mod_cast h01
    have hm' : (m : ℝ) ≤ vt := by exact_mod_cast hm
    have ht' : (s0 : ℝ) ≤ t := by exact_mod_cast ht
    have hne : (s1 : ℝ) - s0 ≠ 0 := sub_ne_zero.2 h01'.ne'
    have at1 : (v0 : ℝ) + (v1 - v0) / (s1 - s0) * (s1 - s0) = v1 := by field_simp; ring
    have g1 : Grow s1 L := grow_of_strong hL
    by_cases h1 : t ≤ s1
    · -- `t` lies on this piece.
      have h1' : (t : ℝ) ≤ s1 := by exact_mod_cast h1
      have hvt : (vt : ℝ) = v0 + (v1 - v0) / (s1 - s0) * (t - s0) := by
        rw [← hv]; simp only [valFrom, ite_eq_left h1]; push_cast; rfl
      have piece : ∀ {x : ℝ}, s0 ≤ x → x ≤ s1 →
          (x ≤ t → gap m (v0 + (v1 - v0) / (s1 - s0) * (x - s0)) x ≤ gap m vt t) ∧
            (t ≤ x → gap m vt t ≤ gap m (v0 + (v1 - v0) / (s1 - s0) * (x - s0)) x) := by
        intro x hx hx1
        rcases hp with hr | hr
        · rw [hvt]
          exact ⟨fun h => gap_rise hr h01 h0 hx h h1', fun h => gap_rise hr h01 h0 ht' h hx1⟩
        · have hv01 : (v0 : ℝ) ≤ v1 := by
            split_ifs at hr <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
            · have : t = s1 := by linarith
              subst this
              have : (vt : ℝ) = v1 := by rw [hvt, at1]
              rw [← this]; exact_mod_cast hr.1
            · have : t = s0 := by linarith
              subst this
              have : (vt : ℝ) = v0 := by rw [hvt]; ring
              rw [← this]; exact_mod_cast hr.2
            · exact_mod_cast hr.1.trans hr.2
          have hb : 0 ≤ ((v1 : ℝ) - v0) / (s1 - s0) :=
            div_nonneg (by linarith) (by linarith)
          constructor <;> intro hxt
          · refine (gap_mono_right ?_).trans (gap_mono_left hm' hxt)
            rw [hvt]; linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hxt (s0 : ℝ)) hb]
          · refine (gap_mono_left hm' hxt).trans (gap_mono_right ?_)
            rw [hvt]; linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hxt (s0 : ℝ)) hb]
      simp only [valR]
      split_ifs with hx
      · exact piece hs hx
      · have hx := (not_le.1 hx).le
        have up : gap m vt t ≤ gap m v1 s1 := by
          have := (piece h01'.le le_rfl).2 h1'
          rwa [at1] at this
        refine ⟨fun h => ?_, fun _ => gap_above hL hm (h0.trans h01.le) h1 up hx⟩
        have e : s = s1 := le_antisymm (h.trans h1') hx
        have e' : (t : ℝ) = s1 := le_antisymm h1' (e ▸ h)
        rw [e, valR_first v1 g1]
        have : (vt : ℝ) = v1 := by rw [hvt, e', at1]
        rw [this, e']
    · -- `t` lies further on.
      have h1 := not_le.1 h1
      have h1' : (s1 : ℝ) < t := by exact_mod_cast h1
      have hv' : valFrom s1 v1 L t = vt := by
        rw [← hv]; simp only [valFrom, ite_eq_right (not_le.2 h1)]
      have rest := fun {x : ℝ} (hx : (s1 : ℝ) ≤ x) =>
        gap_strong hL hm (h0.trans h01.le) h1.le hv' hx
      simp only [valR]
      split_ifs with hx
      · refine ⟨fun _ => ?_, fun h => absurd (h1'.trans_le (h.trans hx)) (lt_irrefl _)⟩
        rcases hp with hr | hr
        · refine (gap_rise hr h01 h0 hs hx le_rfl).trans ?_
          have := (rest le_rfl).1 h1'.le
          rwa [at1, ← valR_first v1 g1]
        · rw [ite_eq_left h1.le] at hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          exact (gap_mono_right (piece_le h01' hs hx (by exact_mod_cast hr.1)
            (by exact_mod_cast hr.2))).trans (gap_mono_left hm' (hx.trans h1'.le))
      · exact rest (not_le.1 hx).le

/-- The mean of the coefficient at `t` and at any `s` is at least `m`. -/
lemma mean_strong : ∀ {L : List (ℚ × ℚ)} {m t vt s0 v0 : ℚ}, strongFrom m t vt s0 v0 L = true →
    ∀ {s : ℝ}, s0 ≤ s → 2 * (m : ℝ) ≤ valR s0 v0 L s + vt
  | [], _, _, _, _, _, h, _, _ => by
    simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [valR]
    exact_mod_cast h.2
  | (s1, v1) :: L, m, t, vt, s0, v0, h, s, hs => by
    simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h01, h2⟩, _⟩, hL⟩ := h
    have h1 : 2 * (m : ℝ) ≤ v1 + vt := by
      cases L with
      | nil =>
        simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq] at hL
        exact_mod_cast hL.2
      | cons p L =>
        simp only [strongFrom, Bool.and_eq_true, decide_eq_true_eq] at hL
        exact_mod_cast hL.1.1.2
    have h2' : 2 * (m : ℝ) ≤ v0 + vt := by exact_mod_cast h2
    simp only [valR]
    split_ifs with hx
    · have := le_piece (V := 2 * (m : ℝ) - vt) (v0 := (v0 : ℝ)) (v1 := (v1 : ℝ))
        (by exact_mod_cast h01) hs hx (by linarith) (by linarith)
      linarith
    · exact mean_strong hL (not_le.1 hx).le

/-! ### For slopes that are vectors -/

variable (A : SecantLaw)

/-- The coefficient, for real numbers. -/
noncomputable def nu (s : ℝ) : ℝ := valR (0 : ℚ) A.start A.knots s

lemma nu_cast (s : ℚ) : A.nu s = (A.val s : ℝ) := by rw [nu, val, ← valR_cast]

/-- The inner product of two slopes is at most the product of their sizes, so what holds for sizes
holds for vectors: `A` and `B` are the squares of the sizes, `C` the inner product. -/
lemma vector_of_size {m x y S T C : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hC : C ^ 2 ≤ S * T)
    (hm : 2 * m ≤ x + y) (h : 0 ≤ (gap m x S - gap m y T) * (√S - √T)) :
    m * (S + T - 2 * C) ≤ x * S + y * T - (x + y) * C := by
  have h1 : C ≤ √S * √T := by
    rw [← Real.sqrt_mul hS]
    exact (le_abs_self C).trans (Real.abs_le_sqrt hC)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x + y - 2 * m by linarith)
  have hs := Real.sq_sqrt hS
  have ht := Real.sq_sqrt hT
  have e : (gap m x S - gap m y T) * (√S - √T) =
      (x - m) * S + (y - m) * T - (x + y - 2 * m) * (√S * √T) := by
    simp only [gap]
    linear_combination (x - m) * hs + (y - m) * ht
  rw [e] at h
  linarith

/-- **From the slope `q`, the flux changes at least `m` times as fast as the slope, for every other
slope `p`**, in the plane: `(ν(|p|²) p − ν(|q|²) q) · (p − q) ≥ m |p − q|²`. -/
theorem strong {m qx qy : ℚ} (h : A.strongAt m (qx * qx + qy * qy) = true) (px py : ℝ) :
    m * ((px - qx) ^ 2 + (py - qy) ^ 2) ≤
      (A.nu (px ^ 2 + py ^ 2) * px - A.val (qx * qx + qy * qy) * qx) * (px - qx) +
        (A.nu (px ^ 2 + py ^ 2) * py - A.val (qx * qx + qy * qy) * qy) * (py - qy) := by
  set t := qx * qx + qy * qy with htd
  simp only [strongAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hm⟩, hs⟩ := h
  have ht : (t : ℝ) = (qx : ℝ) ^ 2 + (qy : ℝ) ^ 2 := by rw [htd]; push_cast; ring
  have hS : 0 ≤ px ^ 2 + py ^ 2 := by positivity
  have key := gap_strong hs hm le_rfl h0 rfl (s := px ^ 2 + py ^ 2) (by exact_mod_cast hS)
  have mean := mean_strong hs (s := px ^ 2 + py ^ 2) (by exact_mod_cast hS)
  have := vector_of_size (m := (m : ℝ)) (x := A.nu (px ^ 2 + py ^ 2)) (y := (A.val t : ℝ)) (T := t)
    (C := px * qx + py * qy) hS (by exact_mod_cast h0)
    (by rw [ht]; nlinarith [sq_nonneg (px * qy - py * qx)]) mean (by
      rcases le_total (px ^ 2 + py ^ 2) (t : ℝ) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (key.1 hle))
          (sub_nonpos.2 (Real.sqrt_le_sqrt hle))
      · exact mul_nonneg (sub_nonneg.2 (key.2 hle)) (sub_nonneg.2 (Real.sqrt_le_sqrt hle)))
  rw [ht] at this
  nlinarith [this]

/-- For a curve that rises, the flux changes at least `m` times as fast as the slope between any two
slopes of the plane. -/
theorem mono {m : ℚ} (h : A.rises m = true) (px py qx qy : ℝ) :
    m * ((px - qx) ^ 2 + (py - qy) ^ 2) ≤
      (A.nu (px ^ 2 + py ^ 2) * px - A.nu (qx ^ 2 + qy ^ 2) * qx) * (px - qx) +
        (A.nu (px ^ 2 + py ^ 2) * py - A.nu (qx ^ 2 + qy ^ 2) * qy) * (py - qy) := by
  have hS : 0 ≤ px ^ 2 + py ^ 2 := by positivity
  have hT : 0 ≤ qx ^ 2 + qy ^ 2 := by positivity
  have c0 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
  have l1 := le_valR h (s := px ^ 2 + py ^ 2) (by rw [c0]; exact hS)
  have l2 := le_valR h (s := qx ^ 2 + qy ^ 2) (by rw [c0]; exact hT)
  have := vector_of_size (m := (m : ℝ)) (x := A.nu (px ^ 2 + py ^ 2)) (y := A.nu (qx ^ 2 + qy ^ 2))
    (C := px * qx + py * qy) hS hT (by nlinarith [sq_nonneg (px * qy - py * qx)])
    (by simp only [nu]; linarith) (by
      rcases le_total (px ^ 2 + py ^ 2) (qx ^ 2 + qy ^ 2) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.2 (gap_rises h le_rfl (by rw [c0]; exact hS) hle))
          (sub_nonpos.2 (Real.sqrt_le_sqrt hle))
      · exact mul_nonneg (sub_nonneg.2 (gap_rises h le_rfl (by rw [c0]; exact hT) hle))
          (sub_nonneg.2 (Real.sqrt_le_sqrt hle)))
  nlinarith [this]

/-- The coefficient of a curve that rises is a continuous function. -/
lemma nu_continuous {m : ℚ} (h : A.rises m = true) : Continuous A.nu :=
  valR_continuous _ (grow_of_rises h)

lemma le_nu {m : ℚ} (h : A.rises m = true) {s : ℝ} (hs : 0 ≤ s) : (m : ℝ) ≤ A.nu s :=
  le_valR h (by rw [Rat.cast_zero]; exact hs)

/-- The coefficient has a largest value. -/
lemma nu_bounded {m : ℚ} (h : A.rises m = true) : ∃ V : ℝ, ∀ s, 0 ≤ s → A.nu s ≤ V := by
  have go : ∀ (L : List (ℚ × ℚ)) (s0 v0 : ℚ), Grow s0 L →
      ∃ V : ℝ, (v0 : ℝ) ≤ V ∧ ∀ s : ℝ, s0 ≤ s → valR s0 v0 L s ≤ V := by
    intro L
    induction L with
    | nil => exact fun s0 v0 _ => ⟨v0, le_rfl, fun _ _ => le_rfl⟩
    | cons p L ih =>
      intro s0 v0 hg
      obtain ⟨V, h1, h2⟩ := ih p.1 p.2 hg.2
      refine ⟨max v0 V, le_max_left _ _, fun s hs => ?_⟩
      simp only [valR]
      split_ifs with hx
      · exact piece_le (by exact_mod_cast hg.1) hs hx (le_max_left _ _)
          (h1.trans (le_max_right _ _))
      · exact (h2 s (not_le.1 hx).le).trans (le_max_right _ _)
  obtain ⟨V, _, hV⟩ := go _ _ _ (grow_of_rises h)
  exact ⟨V, fun s hs => hV s (by rw [Rat.cast_zero]; exact hs)⟩

/-! ### The energy -/

/-- The energy per volume, for real numbers: `½ ∫₀ˢ ν`. -/
noncomputable def W (s : ℝ) : ℝ := (∫ x in (0 : ℝ)..s, A.nu x) / 2

lemma sumFrom_cast : ∀ {L : List (ℚ × ℚ)} {s0 : ℚ} (v0 : ℚ), Grow s0 L → ∀ {s : ℚ}, s0 ≤ s →
    (sumFrom s0 v0 L s : ℝ) = ∫ x in (s0 : ℝ)..s, valR s0 v0 L x
  | [], s0, v0, _, s, _ => by
    simp only [sumFrom, valR, intervalIntegral.integral_const, smul_eq_mul]
    push_cast; ring
  | (s1, v1) :: L, s0, v0, hg, s, hs => by
    have h01 : (s0 : ℝ) < s1 := by exact_mod_cast hg.1
    have hs' : (s0 : ℝ) ≤ s := by exact_mod_cast hs
    have first : ∀ {x : ℝ}, s0 ≤ x → x ≤ s1 → ∫ y in (s0 : ℝ)..x, valR s0 v0 ((s1, v1) :: L) y =
        v0 * (x - s0) + (v1 - v0) / (s1 - s0) * (x - s0) ^ 2 / 2 := by
      intro x hx hx1
      have e : ∫ y in (s0 : ℝ)..x, valR s0 v0 ((s1, v1) :: L) y =
          ∫ y in (s0 : ℝ)..x, ((v0 : ℝ) + (v1 - v0) / (s1 - s0) * (y - s0)) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx] at hy
        simp only [valR, ite_eq_left (hy.2.trans hx1)]
      have d : ∀ y ∈ uIcc (s0 : ℝ) x, HasDerivAt
          (fun y => (v0 : ℝ) * (y - s0) + (v1 - v0) / (s1 - s0) * (y - s0) ^ 2 / 2)
          ((v0 : ℝ) + (v1 - v0) / (s1 - s0) * (y - s0)) y := by
        intro y _
        have h1 := (hasDerivAt_id y).sub_const (s0 : ℝ)
        have h2 := ((h1.pow 2).const_mul (((v1 : ℝ) - v0) / (s1 - s0))).div_const 2
        refine ((h1.const_mul (v0 : ℝ)).add h2).congr_deriv ?_
        simp only [id]; ring
      rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt d
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    by_cases h1 : s ≤ s1
    · rw [first hs' (by exact_mod_cast h1)]
      simp only [sumFrom, ite_eq_left h1]
      push_cast; ring
    · have h1 := not_le.1 h1
      have h1' : (s1 : ℝ) < s := by exact_mod_cast h1
      have cont := valR_continuous v0 hg
      have cont1 := valR_continuous v1 hg.2
      rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ (s1 : ℝ))
        (cont.intervalIntegrable _ _), first h01.le le_rfl]
      have e : ∫ y in (s1 : ℝ)..s, valR s0 v0 ((s1, v1) :: L) y =
          ∫ y in (s1 : ℝ)..s, valR s1 v1 L y := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le h1'.le] at hy
        simp only [valR]
        split_ifs with hy1
        · have : y = s1 := le_antisymm hy1 hy.1
          have hp : (s1 : ℝ) - s0 ≠ 0 := sub_ne_zero.2 h01.ne'
          rw [this, valR_first v1 hg.2]; field_simp; ring
        · rfl
      rw [e, ← sumFrom_cast v1 hg.2 h1.le]
      simp only [sumFrom, ite_eq_right (not_le.2 h1)]
      have hp : (s1 : ℝ) - s0 ≠ 0 := sub_ne_zero.2 h01.ne'
      push_cast
      field_simp
      ring

/-- `energy` is the energy `W`. -/
lemma energy_cast {m : ℚ} (h : A.rises m = true) {s : ℚ} (hs : 0 ≤ s) :
    (A.energy s : ℝ) = A.W s := by
  rw [energy, Rat.cast_div, sumFrom_cast _ (grow_of_rises h) hs, W]
  simp only [nu, Rat.cast_zero]; norm_num

lemma hasDerivAt_W {m : ℚ} (h : A.rises m = true) (s : ℝ) : HasDerivAt A.W (A.nu s / 2) s := by
  have c := A.nu_continuous h
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).div_const 2

lemma W_continuous {m : ℚ} (h : A.rises m = true) : Continuous A.W :=
  continuous_iff_continuousAt.2 fun s => (A.hasDerivAt_W h s).continuousAt

/-- **The energy lies above its tangent at the slope `q`**, by at least `m/2 |p − q|²`, if the flux
changes at least `m` times as fast as the slope, seen from `q`. -/
theorem energy_above {r : ℚ} (h : A.rises r = true) {m qx qy : ℝ}
    (hm : ∀ px py : ℝ, m * ((px - qx) ^ 2 + (py - qy) ^ 2) ≤
      (A.nu (px ^ 2 + py ^ 2) * px - A.nu (qx ^ 2 + qy ^ 2) * qx) * (px - qx) +
        (A.nu (px ^ 2 + py ^ 2) * py - A.nu (qx ^ 2 + qy ^ 2) * qy) * (py - qy)) (px py : ℝ) :
    A.nu (qx ^ 2 + qy ^ 2) * (qx * (px - qx) + qy * (py - qy)) +
        m / 2 * ((px - qx) ^ 2 + (py - qy) ^ 2) ≤
      A.W (px ^ 2 + py ^ 2) - A.W (qx ^ 2 + qy ^ 2) := by
  set a := px - qx
  set b := py - qy
  set N := A.nu (qx ^ 2 + qy ^ 2)
  -- Along the way from `q` to `p`.
  set G : ℝ → ℝ := fun x => A.W ((qx + x * a) ^ 2 + (qy + x * b) ^ 2) -
    N * (qx * a + qy * b) * x - m / 2 * (a ^ 2 + b ^ 2) * x ^ 2
  have hd : ∀ x, HasDerivAt G (A.nu ((qx + x * a) ^ 2 + (qy + x * b) ^ 2) *
      ((qx + x * a) * a + (qy + x * b) * b) - N * (qx * a + qy * b) -
        m * (a ^ 2 + b ^ 2) * x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => qx + x * a) a x := by
      simpa using ((hasDerivAt_id x).mul_const a).const_add qx
    have h2 : HasDerivAt (fun x : ℝ => qy + x * b) b x := by
      simpa using ((hasDerivAt_id x).mul_const b).const_add qy
    have h3 := (A.hasDerivAt_W h ((qx + x * a) ^ 2 + (qy + x * b) ^ 2)).comp x
      ((h1.pow 2).add (h2.pow 2))
    have h4 := (hasDerivAt_id x).const_mul (N * (qx * a + qy * b))
    have h5 := ((hasDerivAt_id x).pow 2).const_mul (m / 2 * (a ^ 2 + b ^ 2))
    refine ((h3.sub h4).sub h5).congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have mono : MonotoneOn G (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := hm (qx + x * a) (qy + x * b)
    have e : x * (A.nu ((qx + x * a) ^ 2 + (qy + x * b) ^ 2) *
        ((qx + x * a) * a + (qy + x * b) * b) - N * (qx * a + qy * b) -
          m * (a ^ 2 + b ^ 2) * x) ≥ 0 := by
      simp only [N] at this ⊢
      nlinarith [this]
    exact nonneg_of_mul_nonneg_right e hx.1
  have := mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [G, a, b] at this ⊢
  simp only [zero_mul, add_zero, mul_zero, sub_zero, one_mul, mul_one, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_sub_cancel] at this
  linarith

end SecantLaw

end Englib
