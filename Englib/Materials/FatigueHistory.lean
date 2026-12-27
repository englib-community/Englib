/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula
public import Englib.Core.Parallel
public import Englib.Materials.FatigueHistory.Defs
public import Englib.Materials.Rainflow
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.FieldSimp

/-!
# Fatigue damage of a load history

A part sees an irregular load. The stress is the load times a factor (the stress for one unit of
load), known within a range. The history is counted by the four-point rainflow method, each cycle is
corrected for its mean stress, its damage is one over the life of an S–N curve, and the damages
are added (Miner's rule). This file proves that the exact test of the checker bounds this damage
**for every value of the factor in its range**.

## Main definitions

* `FatigueHistory.Curve.damage`: the damage of one cycle over the reals: a power law, or points
  joined by straight lines in logarithmic scales.
* `FatigueHistory.corrected`: the stress of a cycle, corrected for its mean stress.
* `FatigueHistory.Data.damage`: the damage of the history at a factor.
* `FatigueHistory.Data.Inside`: every cycle is inside the range of the curve, and its mean stress
  below the strength.

## Main statements

* `FatigueHistory.Curve.damage_mono`: more stress, more damage.
* `FatigueHistory.Curve.damage_le_perCycle`: the damage that the checker adds for a cycle is at
  least the one of the curve.
* `FatigueHistory.Data.damage_mono`: **the damage grows with the load factor**.
* `FatigueHistory.Data.damage_le`: **the check bounds the damage for every factor in its range**.

## Implementation notes

Miner's rule is a model: it adds the damages whatever the order of the cycles, and real parts can
fail at sums below or above 1. The curve, the correction and the limit are the user's.

## References

* D. Roylance, *Fatigue*, module of the course 3.11 of the Massachusetts Institute of Technology,
  2001 (S–N curves, the Goodman diagram, Miner's law and its limits),
  <https://web.mit.edu/course/3/3.11/www/modules/fatigue.pdf>

## Tags

fatigue, rainflow, Palmgren-Miner, Basquin, S-N curve, Goodman, mean stress, load spectrum

## Summary

- Contents: fatigue damage of an irregular load history (rainflow, S–N curve, Miner's rule)
- Results: **the damage bounded for every load factor in a range**; it grows with the load

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace FatigueHistory

/-! ### The curve over the reals -/

/-- The damage of one cycle between points `(stress, life)`: one over the life, on straight lines
in logarithmic scales of stress and life. -/
noncomputable def logLine : List (ℚ × ℚ) → ℝ → ℝ
  | [], _ => 0
  | [p], _ => 1 / p.2
  | p :: q :: t, S =>
    if S ≤ q.1 then
      1 / p.2 * (S / p.1) ^ (Real.log ((p.2 : ℝ) / q.2) / Real.log ((q.1 : ℝ) / p.1))
    else logLine (q :: t) S

/-- **The damage of one cycle** of stress `S`: one over the life given by the curve. Below the least
stress of the curve, that of the least stress, or none if it is an endurance limit. The curve says
nothing above its greatest stress. -/
noncomputable def Curve.damage (c : Curve) (b : Below) (S : ℝ) : ℝ :=
  if S < c.lo ∧ b = .none then 0 else
    match c with
    | .basquin C m lo _ => max S lo ^ m / C
    | .points l => logLine l (max S (l.headD (0, 0)).1)

theorem pointsOk_cons {p q : ℚ × ℚ} {t : List (ℚ × ℚ)} (h : pointsOk (p :: q :: t) = true) :
    0 < p.1 ∧ 0 < q.2 ∧ p.1 < q.1 ∧ q.1 * q.2 ≤ p.1 * p.2 ∧ pointsOk (q :: t) = true := by
  simpa [pointsOk, and_assoc] using h

/-- One line between two points in logarithmic scales: its exponent is at least 1, it ends at the
second point, and it lies below its chords. -/
theorem line_facts {s₁ n₁ s₂ n₂ : ℝ} (h1 : 0 < s₁) (h2 : 0 < n₂) (h12 : s₁ < s₂)
    (hs : s₂ * n₂ ≤ s₁ * n₁) :
    let k := Real.log (n₁ / n₂) / Real.log (s₂ / s₁)
    0 < n₁ ∧ 1 ≤ k ∧ (s₂ / s₁) ^ k = n₁ / n₂ ∧
      ∀ x y S, 0 ≤ x → x < y → x ≤ S → S ≤ y → 1 / n₁ * (S / s₁) ^ k ≤
        1 / n₁ * (x / s₁) ^ k +
          (S - x) * ((1 / n₁ * (y / s₁) ^ k - 1 / n₁ * (x / s₁) ^ k) / (y - x)) := by
  intro k
  have hs2 : 0 < s₂ := h1.trans h12
  have hn1 : 0 < n₁ := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hs2 h2) hs) h1.le
  have hr : 1 < s₂ / s₁ := (one_lt_div h1).mpr h12
  have hle : s₂ / s₁ ≤ n₁ / n₂ := by
    rw [div_le_div_iff₀ h1 h2]; linarith
  have hlog : 0 < Real.log (s₂ / s₁) := Real.log_pos hr
  have hk : 1 ≤ k := by
    rw [one_le_div hlog]
    exact Real.log_le_log (by positivity) hle
  have hpow : (s₂ / s₁) ^ k = n₁ / n₂ := by
    rw [Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hlog.ne',
      Real.exp_log (by positivity)]
  refine ⟨hn1, hk, hpow, fun x y S hx0 hxy hS1 hS2 => ?_⟩
  have hd : 0 < y - x := sub_pos.mpr hxy
  set a := (S - x) / (y - x) with ha
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hS1) hd.le
  have ha1 : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hconv := (convexOn_rpow hk).2 (x := x / s₁) (y := y / s₁)
    (Set.mem_Ici.mpr (div_nonneg hx0 h1.le)) (Set.mem_Ici.mpr (div_nonneg (hx0.trans hxy.le) h1.le))
    (sub_nonneg.mpr ha1) ha0 (by ring)
  have hx : (1 - a) • (x / s₁) + a • (y / s₁) = S / s₁ := by
    rw [smul_eq_mul, smul_eq_mul, ha]; field_simp; ring
  simp only at hconv
  rw [hx, smul_eq_mul, smul_eq_mul] at hconv
  calc 1 / n₁ * (S / s₁) ^ k ≤ 1 / n₁ * ((1 - a) * (x / s₁) ^ k + a * (y / s₁) ^ k) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = _ := by rw [ha]; ring

/-- A table read by straight lines lies above every function that lies below its chords and below
the table at its points. -/
theorem le_along {f : ℝ → ℝ} (hf : ∀ x y S, 0 ≤ x → x < y → x ≤ S → S ≤ y →
    f S ≤ f x + (S - x) * ((f y - f x) / (y - x))) {S : ℚ} : ∀ T : List (ℚ × ℚ),
    (∀ x ∈ T, 0 ≤ x.1 ∧ f x.1 ≤ x.2) → T.Pairwise (fun x y => x.1 < y.1) →
    (∀ x ∈ T.head?, x.1 ≤ S) → (∃ x ∈ T.getLast?, S ≤ x.1) → f S ≤ (Curve.along T S : ℚ)
  | [], _, _, _, h => by simp at h
  | [x], hT, _, h1, h2 => by
    have e : S = x.1 := le_antisymm (by simpa using h2) (by simpa using h1)
    rw [e]
    exact (hT x (by simp)).2
  | x :: y :: t, hT, hp, h1, h2 => by
    have hx := hT x (by simp)
    have hy := hT y (by simp)
    have hxy : x.1 < y.1 := (List.pairwise_cons.mp hp).1 y (by simp)
    have h1 : x.1 ≤ S := by simpa using h1
    rw [Curve.along]
    split
    · rename_i hS
      have hxy' : (0 : ℝ) < y.1 - x.1 := by exact_mod_cast sub_pos.mpr hxy
      have h1' : (x.1 : ℝ) ≤ S := by exact_mod_cast h1
      have hS' : (S : ℝ) ≤ y.1 := by exact_mod_cast hS
      refine (hf x.1 y.1 S (by exact_mod_cast hx.1) (by exact_mod_cast hxy) h1' hS').trans ?_
      push_cast
      set a := ((S : ℝ) - x.1) / (y.1 - x.1) with ha
      have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr h1') hxy'.le
      have ha1 : a ≤ 1 := (div_le_one hxy').mpr (by linarith)
      have e : ∀ u v : ℝ, u + (S - x.1) * ((v - u) / (y.1 - x.1)) = (1 - a) * u + a * v := by
        intro u v; rw [ha]; ring
      rw [e, e]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ha1))
        (mul_le_mul_of_nonneg_left hy.2 ha0)
    · rename_i hS
      refine le_along hf (y :: t) (fun z hz => hT z (List.mem_cons_of_mem _ hz))
        (List.pairwise_cons.mp hp).2 (by simpa using (not_le.mp hS).le) ?_
      simpa [List.getLast?_cons_cons] using h2

theorem line_le_lineHi {p q : ℚ × ℚ} (h1 : 0 < p.1) (h2 : 0 < q.2) (h12 : p.1 < q.1)
    (hs : q.1 * q.2 ≤ p.1 * p.2) {s : ℚ} (hs1 : p.1 ≤ s) (hs2 : s ≤ q.1) :
    1 / (p.2 : ℝ) * ((s : ℝ) / p.1) ^
      (Real.log ((p.2 : ℝ) / q.2) / Real.log ((q.1 : ℝ) / p.1)) ≤ (Curve.lineHi p q s : ℚ) := by
  have h1' : (0 : ℝ) < p.1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) < q.2 := by exact_mod_cast h2
  have h12' : (p.1 : ℝ) < q.1 := by exact_mod_cast h12
  have hs' : (q.1 : ℝ) * q.2 ≤ p.1 * p.2 := by exact_mod_cast hs
  obtain ⟨hn1, hk, hpow, _⟩ := line_facts h1' h2' h12' hs'
  set k := Real.log ((p.2 : ℝ) / q.2) / Real.log ((q.1 : ℝ) / p.1) with hkdef
  have hend : 1 / (p.2 : ℝ) * (q.1 / p.1) ^ k = 1 / q.2 := by
    rw [hpow]; field_simp
  have hs0 : (0 : ℝ) < s / p.1 := div_pos (by exact_mod_cast h1.trans_le hs1) h1'
  unfold Curve.lineHi
  split
  · rename_i e
    rw [e, div_self h1'.ne', Real.one_rpow]; push_cast; rw [mul_one]
  · split
    · rename_i e
      rw [e, hend]; push_cast; exact le_rfl
    · split
      · rename_i J hJ
        rw [Formula.encloseQ_eq] at hJ
        have hb : Formula.InBox #[⟨s, s⟩] (fun _ => (s : ℝ)) := by
          intro i hi
          have : i = 0 := by simpa using hi
          subst this
          exact ⟨le_rfl, le_rfl⟩
        have := (Formula.mem_enclose hb _ hJ).2
        refine le_trans (le_of_eq ?_) this
        rw [Real.rpow_def_of_pos hs0, hkdef]
        simp only [Curve.lineFormula, Formula.eval]
        push_cast
        rw [mul_comm (Real.log ((s : ℝ) / p.1)), one_div, inv_mul_eq_div]
      · push_cast
        rw [← hend]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le ?_ (zero_le_one.trans hk))
          (by positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hs2) h1'.le

/-- The checker's cuts of a line lie above it. -/
theorem line_le_segment {p q : ℚ × ℚ} (h1 : 0 < p.1) (h2 : 0 < q.2) (h12 : p.1 < q.1)
    (hs : q.1 * q.2 ≤ p.1 * p.2) {S : ℚ} (hS1 : p.1 ≤ S) (hS2 : S ≤ q.1) :
    1 / (p.2 : ℝ) * ((S : ℝ) / p.1) ^
      (Real.log ((p.2 : ℝ) / q.2) / Real.log ((q.1 : ℝ) / p.1)) ≤
        (Curve.along (Curve.segment p q) S : ℚ) := by
  have hc : (0 : ℚ) < Curve.cuts := by norm_num [Curve.cuts]
  have hh : 0 < (q.1 - p.1) / Curve.cuts := div_pos (sub_pos.mpr h12) hc
  have hlast : p.1 + (Curve.cuts : ℚ) * ((q.1 - p.1) / Curve.cuts) = q.1 := by field_simp; ring
  refine le_along (f := fun S => 1 / (p.2 : ℝ) * (S / p.1) ^
      (Real.log ((p.2 : ℝ) / q.2) / Real.log ((q.1 : ℝ) / p.1)))
    (line_facts (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h12)
      (by exact_mod_cast hs)).2.2.2 _ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi : i ≤ Curve.cuts := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    have g1 : p.1 ≤ p.1 + (i : ℚ) * ((q.1 - p.1) / Curve.cuts) := by
      have : 0 ≤ (i : ℚ) * ((q.1 - p.1) / Curve.cuts) := by positivity
      linarith
    have g2 : p.1 + (i : ℚ) * ((q.1 - p.1) / Curve.cuts) ≤ q.1 := by
      rw [← hlast]
      have : (i : ℚ) * ((q.1 - p.1) / Curve.cuts) ≤ Curve.cuts * ((q.1 - p.1) / Curve.cuts) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
      rw [hlast]; linarith
    exact ⟨h1.le.trans g1, line_le_lineHi h1 h2 h12 hs g1 g2⟩
  · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {i j} hij => ?_)
    have : (i : ℚ) < j := by exact_mod_cast hij
    have := mul_lt_mul_of_pos_right this hh
    simp only
    linarith
  · intro x hx
    have : (List.range (Curve.cuts + 1)).head? = some 0 := rfl
    rw [Curve.segment, List.head?_map, this] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
    rw [← hx]; simpa using hS1
  · have : (List.range (Curve.cuts + 1)).getLast? = some Curve.cuts := rfl
    rw [Curve.segment, List.getLast?_map, this]
    refine ⟨_, rfl, ?_⟩
    simp only
    rw [hlast]; exact hS2

/-- The lines of a curve given by points: its values and its rise. -/
theorem logLine_facts : ∀ (l : List (ℚ × ℚ)) (p : ℚ × ℚ) (t : List (ℚ × ℚ)), l = p :: t →
    pointsOk l = true → (0 : ℝ) < p.1 ∧ (0 : ℝ) < p.2 ∧
      (∀ S : ℝ, p.1 ≤ S → (1 : ℝ) / p.2 ≤ logLine l S) ∧
      (∀ S T : ℝ, p.1 ≤ S → S ≤ T → logLine l S ≤ logLine l T) ∧
      (∀ S : ℚ, t ≠ [] → p.1 ≤ S → S ≤ (l.getLastD (0, 0)).1 →
        logLine l S ≤ (Curve.read (Curve.linesOf l) S : ℚ))
  | [], p, t, h, _ => by simp at h
  | [r], p, t, h, hok => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    simp only [pointsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨by exact_mod_cast hok.1, by exact_mod_cast hok.2, fun S _ => le_rfl,
      fun S T _ _ => le_rfl, fun S h _ _ => absurd rfl h⟩
  | r :: q :: t', p, t, h, hok => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    obtain ⟨h1, h2, h12, hs, hok'⟩ := pointsOk_cons hok
    obtain ⟨g1, g2, g3, g4, g5⟩ := logLine_facts (q :: t') q t' rfl hok'
    have h1' : (0 : ℝ) < r.1 := by exact_mod_cast h1
    have h2' : (0 : ℝ) < q.2 := by exact_mod_cast h2
    have h12' : (r.1 : ℝ) < q.1 := by exact_mod_cast h12
    have hs' : (q.1 : ℝ) * q.2 ≤ r.1 * r.2 := by exact_mod_cast hs
    obtain ⟨hn1, hk, hpow, _⟩ := line_facts h1' h2' h12' hs'
    set k := Real.log ((r.2 : ℝ) / q.2) / Real.log ((q.1 : ℝ) / r.1) with hkdef
    have hk0 : 0 ≤ k := zero_le_one.trans hk
    have hr : 0 < (1 : ℝ) / r.2 := by positivity
    have hline : ∀ S : ℝ, S ≤ q.1 → logLine (r :: q :: t') S = 1 / r.2 * (S / r.1) ^ k :=
      fun S hS => by rw [logLine, ite_eq_left hS]
    have hrest : ∀ S : ℝ, ¬ S ≤ q.1 → logLine (r :: q :: t') S = logLine (q :: t') S :=
      fun S hS => by rw [logLine, ite_eq_right hS]
    have hmono : ∀ S T : ℝ, (r.1 : ℝ) ≤ S → S ≤ T →
        1 / (r.2 : ℝ) * (S / r.1) ^ k ≤ 1 / r.2 * (T / r.1) ^ k := fun S T hS hT =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (h1'.le.trans hS) h1'.le)
        (div_le_div_of_nonneg_right hT h1'.le) hk0) hr.le
    have hstart : 1 / (r.2 : ℝ) * (r.1 / r.1) ^ k = 1 / r.2 := by
      rw [div_self h1'.ne', Real.one_rpow, mul_one]
    have hend : 1 / (r.2 : ℝ) * (q.1 / r.1) ^ k = 1 / q.2 := by
      rw [hpow]; field_simp
    refine ⟨h1', hn1, fun S hS => ?_, fun S T hS hT => ?_, fun S _ hS hhi => ?_⟩
    · by_cases hq : S ≤ q.1
      · rw [hline S hq]; exact hstart.symm.le.trans (hmono _ _ le_rfl hS)
      · rw [hrest S hq]
        refine le_trans ?_ (g3 S (not_le.mp hq).le)
        exact hstart.symm.le.trans ((hmono _ _ le_rfl h12'.le).trans hend.le)
    · by_cases hq : T ≤ q.1
      · rw [hline T hq, hline S (hT.trans hq)]; exact hmono _ _ hS hT
      · rw [hrest T hq]
        by_cases hq' : S ≤ q.1
        · rw [hline S hq']
          refine le_trans ?_ (g3 T (not_le.mp hq).le)
          rw [← hend]
          exact hmono _ _ hS hq'
        · rw [hrest S hq']; exact g4 S T (not_le.mp hq').le hT
    · rw [Curve.linesOf, Curve.read]
      by_cases hq : S ≤ q.1
      · rw [hline S (by exact_mod_cast hq), ite_eq_left hq]
        exact line_le_segment h1 h2 h12 hs hS hq
      · rw [hrest S (by exact_mod_cast hq), ite_eq_right hq]
        have hhi' : S ≤ ((q :: t').getLastD (0, 0)).1 := by
          simpa [List.getLastD_cons] using hhi
        refine g5 S ?_ (not_le.mp hq).le hhi'
        rintro rfl
        exact hq (by simpa using hhi')

theorem points_hi_pos : ∀ l : List (ℚ × ℚ), pointsOk l = true → l ≠ [] →
    0 < (l.getLastD (0, 0)).1
  | [], _, h => absurd rfl h
  | [p], h, _ => by
    simp only [pointsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | p :: q :: t, h, _ => by
    have := points_hi_pos (q :: t) (pointsOk_cons h).2.2.2.2 (by simp)
    simpa [List.getLastD] using this

namespace Curve

variable {c : Curve}

/-- The greatest stress of a valid curve is above 0. -/
theorem hi_pos (hc : c.Valid) : 0 < c.hi := by
  cases c with
  | basquin C m lo hi => exact hc.2.2.1.trans_le hc.2.2.2
  | points l => exact points_hi_pos l hc.2 (by rintro rfl; simp [Valid] at hc)

theorem lo_le_hi (hc : c.Valid) : c.lo ≤ c.hi := by
  cases c with
  | basquin C m lo hi => exact hc.2.2.2
  | points l =>
    have key : ∀ (l : List (ℚ × ℚ)) (p : ℚ × ℚ), pointsOk (p :: l) = true →
        p.1 ≤ ((p :: l).getLastD (0, 0)).1 := by
      intro l
      induction l with
      | nil => intro p _; simp
      | cons q t ih =>
        intro p h
        obtain ⟨_, _, h12, _, h⟩ := pointsOk_cons h
        exact h12.le.trans (by simpa [List.getLastD_cons] using ih q h)
    cases l with
    | nil => simp [Valid] at hc
    | cons p t => exact key t p hc.2

theorem damage_nonneg (hc : c.Valid) (b : Below) (S : ℝ) : 0 ≤ c.damage b S := by
  unfold damage
  split
  · exact le_rfl
  · cases c with
    | basquin C m lo hi =>
      obtain ⟨h1, h2, h3, h4⟩ := hc
      have h1' : (0 : ℝ) < C := by exact_mod_cast h1
      have h3' : (0 : ℝ) < lo := by exact_mod_cast h3
      exact div_nonneg (pow_nonneg (h3'.le.trans (le_max_right _ _)) _) h1'.le
    | points l =>
      cases l with
      | nil => simp [Valid] at hc
      | cons p t =>
        obtain ⟨g1, g2, g3, _⟩ := logLine_facts _ p t rfl hc.2
        exact le_trans (by positivity) (g3 _ (le_max_right _ _))

/-- **More stress, more damage.** -/
theorem damage_mono (hc : c.Valid) (b : Below) {S T : ℝ} (h : S ≤ T) :
    c.damage b S ≤ c.damage b T := by
  by_cases hS : S < c.lo ∧ b = .none
  · unfold damage; rw [ite_eq_left hS]; exact damage_nonneg hc b T
  · have hT : ¬ (T < c.lo ∧ b = .none) := fun hT => hS ⟨h.trans_lt hT.1, hT.2⟩
    unfold damage
    rw [ite_eq_right hS, ite_eq_right hT]
    cases c with
    | basquin C m lo hi =>
      obtain ⟨h1, h2, h3, h4⟩ := hc
      have h1' : (0 : ℝ) < C := by exact_mod_cast h1
      have h3' : (0 : ℝ) < lo := by exact_mod_cast h3
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (h3'.le.trans (le_max_right _ _))
        (max_le_max_right _ h) _) h1'.le
    | points l =>
      cases l with
      | nil => simp [Valid] at hc
      | cons p t =>
        exact (logLine_facts _ p t rfl hc.2).2.2.2.1 _ _ (le_max_right _ _) (max_le_max_right _ h)

/-- **The damage computed by the checker is at least the one of the curve**, up to its greatest
stress. -/
theorem damage_le_perCycle (hc : c.Valid) (b : Below) (S : ℚ) (hS : S ≤ c.hi) :
    c.damage b S ≤ (c.perCycle c.lines b S : ℚ) := by
  rename' hS => hhi
  have e : ((S : ℝ) < c.lo ∧ b = .none) ↔ (S < c.lo ∧ b = .none) := by norm_cast
  unfold damage perCycle
  by_cases hS : S < c.lo ∧ b = .none
  · rw [ite_eq_left (e.mpr hS), ite_eq_left hS]; simp
  · rw [ite_eq_right (fun h => hS (e.mp h)), ite_eq_right hS]
    have em : ((max S c.lo : ℚ) : ℝ) = max (S : ℝ) c.lo := Rat.cast_max _ _
    have ei : (if S < c.lo then c.lo else S) = max S c.lo := by
      split
      · rename_i h; exact (max_eq_right h.le).symm
      · rename_i h; exact (max_eq_left (not_lt.mp h)).symm
    simp only [ei]
    cases c with
    | basquin C m lo hi =>
      simp only [Curve.lo] at em ⊢
      push_cast
      exact le_rfl
    | points l =>
      cases l with
      | nil => simp [Valid] at hc
      | cons p t =>
        simp only [Curve.lo, List.headD_cons] at em ⊢
        rw [← em]
        have ht : t ≠ [] := by rintro rfl; simp [Valid] at hc
        exact (logLine_facts _ p t rfl hc.2).2.2.2.2 _ ht (le_max_right _ _)
          (max_le hhi (lo_le_hi hc))

end Curve

/-! ### The cycles over the reals -/

/-- The corrected stress of a cycle between the stresses `x` and `y`: half their distance, divided
by `1 − mean / strength` for the Goodman line when the mean is above 0; twice that for a curve of
stress ranges. -/
noncomputable def corrected (m : Mean) (isRange : Bool) (x y : ℝ) : ℝ :=
  (if isRange then 2 else 1) *
    match m with
    | .none => |x - y| / 2
    | .goodman u => if 0 < x + y then |x - y| / 2 / (1 - (x + y) / 2 / u) else |x - y| / 2

/-- The mean stress is below the strength of the Goodman line. -/
def meanOk (m : Mean) (x y : ℝ) : Prop :=
  match m with
  | .none => True
  | .goodman u => (x + y) / 2 < u

namespace Data

/-- The full and half cycles of the history, in stresses, when one unit of load gives the stress
`a`. -/
noncomputable def cyclesAt (d : Data) (a : ℝ) : List (ℝ × ℝ) × List (ℝ × ℝ) :=
  Rainflow.cycles d.repeating (d.loads.map fun q : ℚ => a * (q : ℝ))

/-- The damage of one cycle. -/
noncomputable def cycleDamage (d : Data) (x : ℝ × ℝ) : ℝ :=
  d.curve.damage d.below (corrected d.mean d.isRange x.1 x.2)

/-- **The damage of the history** by Miner's rule, for all its repeats, when one unit of load gives
the stress `a`: the damage of each full cycle, and half the damage of each half cycle. -/
noncomputable def damage (d : Data) (a : ℝ) : ℝ :=
  d.repeats * (((d.cyclesAt a).1.map d.cycleDamage).sum +
    ((d.cyclesAt a).2.map d.cycleDamage).sum / 2)

/-- Every cycle is inside the range of the curve, and its mean stress below the strength: the curve
says something about each. -/
def Inside (d : Data) (a : ℝ) : Prop :=
  ∀ x ∈ (d.cyclesAt a).1 ++ (d.cyclesAt a).2,
    meanOk d.mean x.1 x.2 ∧ corrected d.mean d.isRange x.1 x.2 ≤ d.curve.hi

variable {d : Data}

theorem den_facts (l : List ℚ) : ∀ a : ℕ, 0 < a →
    let D := l.foldl (fun a q => if q.den ∣ a then a else a.lcm q.den) a
    0 < D ∧ a ∣ D ∧ ∀ q ∈ l, q.den ∣ D := by
  induction l with
  | nil => intro a ha; exact ⟨ha, dvd_rfl, by simp⟩
  | cons q l ih =>
    intro a ha
    have key : 0 < (if q.den ∣ a then a else a.lcm q.den) ∧
        a ∣ (if q.den ∣ a then a else a.lcm q.den) ∧
        q.den ∣ (if q.den ∣ a then a else a.lcm q.den) := by
      split
      · rename_i h; exact ⟨ha, dvd_rfl, h⟩
      · exact ⟨Nat.lcm_pos ha q.den_pos, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
    obtain ⟨h1, h2, h3⟩ := ih _ key.1
    exact ⟨h1, key.2.1.trans h2, List.forall_mem_cons.mpr ⟨key.2.2.trans h2, h3⟩⟩

theorem den_pos (d : Data) : 0 < d.den := (den_facts d.loads 1 Nat.one_pos).1

theorem keeps_int {b : ℝ} (hb : 0 < b) : Rainflow.Keeps (fun x : ℤ => b * (x : ℝ)) :=
  (Rainflow.keeps_mul hb).comp (f := fun x : ℤ => (x : ℝ))
    { le := fun x y => Int.cast_le
      eq := fun x y => Int.cast_inj
      gap := fun x y z w => by
        rw [Rainflow.gap_eq_abs, Rainflow.gap_eq_abs, Rainflow.gap_eq_abs, Rainflow.gap_eq_abs]
        exact_mod_cast Iff.rfl }

/-- The cycles at any factor are those of the integers, multiplied. -/
theorem cyclesAt_eq (d : Data) {a : ℝ} (ha : 0 < a) :
    let f := fun x : ℤ => a / d.den * (x : ℝ)
    d.cyclesAt a = ((Rainflow.cycles d.repeating d.ints).1.map (Prod.map f f),
      (Rainflow.cycles d.repeating d.ints).2.map (Prod.map f f)) := by
  intro f
  have hD : (0 : ℝ) < d.den := by exact_mod_cast d.den_pos
  rw [← Rainflow.cycles_map (keeps_int (div_pos ha hD)), cyclesAt]
  congr 1
  rw [ints, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨m, hm⟩ := (den_facts d.loads 1 Nat.one_pos).2.2 q hq
  have hm : d.den = q.den * m := hm
  have hq0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    have : m = 0 := by exact_mod_cast h
    rw [hm, this, mul_zero, Nat.cast_zero] at hD
    exact lt_irrefl _ hD
  have e : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  simp only [Function.comp_apply]
  rw [hm, Nat.mul_div_cancel_left _ q.den_pos, e]
  push_cast
  field_simp

/-! ### The corrected stress grows with the factor -/

theorem corrected_mono {m : Mean} (hm : m.Valid) (r : Bool) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {x y : ℝ} (h : meanOk m (b * x) (b * y)) :
    meanOk m (a * x) (a * y) ∧ corrected m r (a * x) (a * y) ≤ corrected m r (b * x) (b * y) := by
  have hb : 0 < b := ha.trans_le hab
  have hw : (0 : ℝ) ≤ if r = true then 2 else 1 := by split <;> norm_num
  have habs : ∀ t : ℝ, 0 < t → |t * x - t * y| = t * |x - y| := fun t ht => by
    rw [← mul_sub, abs_mul, abs_of_pos ht]
  have hA : a * |x - y| / 2 ≤ b * |x - y| / 2 := by
    have := mul_le_mul_of_nonneg_right hab (abs_nonneg (x - y)); linarith
  cases m with
  | none =>
    refine ⟨trivial, mul_le_mul_of_nonneg_left ?_ hw⟩
    simp only [habs a ha, habs b hb]
    exact hA
  | goodman u =>
    have hu : (0 : ℝ) < u := by exact_mod_cast (hm : 0 < u)
    have h : (b * x + b * y) / 2 < u := h
    have hs : ∀ t : ℝ, t * x + t * y = t * (x + y) := fun t => by ring
    have h2 : (a * x + a * y) / 2 < u := by
      rw [hs] at h ⊢
      rcases le_total 0 (x + y) with h0 | h0
      · have := mul_le_mul_of_nonneg_right hab h0; linarith
      · have := mul_nonpos_of_nonneg_of_nonpos ha.le h0; linarith
    refine ⟨h2, mul_le_mul_of_nonneg_left ?_ hw⟩
    simp only [habs a ha, habs b hb]
    rw [hs, hs] at *
    by_cases h0 : 0 < x + y
    · rw [ite_eq_left (mul_pos ha h0), ite_eq_left (mul_pos hb h0)]
      have e1 : 0 < 1 - b * (x + y) / 2 / u := by
        rw [sub_pos, div_lt_one hu]; exact h
      have e2 : 1 - b * (x + y) / 2 / u ≤ 1 - a * (x + y) / 2 / u := by
        have := mul_le_mul_of_nonneg_right hab h0.le
        have := div_le_div_of_nonneg_right (show a * (x + y) / 2 ≤ b * (x + y) / 2 by linarith)
          hu.le
        linarith
      exact div_le_div₀ (by positivity) hA e1 e2
    · rw [ite_eq_right (fun h => h0 (pos_of_mul_pos_right h ha.le)),
        ite_eq_right (fun h => h0 (pos_of_mul_pos_right h hb.le))]
      exact hA

/-- **The damage grows with the load factor**, and what is inside the curve at the greatest factor
is inside at every smaller one. -/
theorem damage_mono (hd : d.Valid) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : d.Inside b) :
    d.Inside a ∧ d.damage a ≤ d.damage b := by
  have hb : 0 < b := ha.trans_le hab
  have hD : (0 : ℝ) < d.den := by exact_mod_cast d.den_pos
  obtain ⟨_, _, _, _, _, hc, hm, _⟩ := hd
  have key : ∀ x : ℤ × ℤ, meanOk d.mean (b / d.den * x.1) (b / d.den * x.2) →
      meanOk d.mean (a / d.den * x.1) (a / d.den * x.2) ∧
      corrected d.mean d.isRange (a / d.den * x.1) (a / d.den * x.2) ≤
        corrected d.mean d.isRange (b / d.den * x.1) (b / d.den * x.2) := fun x hx =>
    corrected_mono hm d.isRange (div_pos ha hD) (div_le_div_of_nonneg_right hab hD.le) hx
  rw [Inside, cyclesAt_eq d hb] at h
  have h' : ∀ x ∈ (Rainflow.cycles d.repeating d.ints).1 ++
      (Rainflow.cycles d.repeating d.ints).2,
      meanOk d.mean (b / d.den * x.1) (b / d.den * x.2) ∧
        corrected d.mean d.isRange (b / d.den * x.1) (b / d.den * x.2) ≤ d.curve.hi := by
    intro x hx
    refine h (Prod.map (fun x : ℤ => b / d.den * (x : ℝ)) (fun x : ℤ => b / d.den * (x : ℝ)) x) ?_
    rw [← List.map_append]
    exact List.mem_map_of_mem hx
  constructor
  · rw [Inside, cyclesAt_eq d ha]
    intro x hx
    rw [← List.map_append] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨g1, g2⟩ := h' y hy
    exact ⟨(key y g1).1, (key y g1).2.trans g2⟩
  · have sum_le : ∀ l : List (ℤ × ℤ), (∀ x ∈ l, x ∈ (Rainflow.cycles d.repeating d.ints).1 ++
        (Rainflow.cycles d.repeating d.ints).2) →
        ((l.map (Prod.map (fun x : ℤ => a / d.den * (x : ℝ))
          (fun x : ℤ => a / d.den * (x : ℝ)))).map d.cycleDamage).sum ≤
        ((l.map (Prod.map (fun x : ℤ => b / d.den * (x : ℝ))
          (fun x : ℤ => b / d.den * (x : ℝ)))).map d.cycleDamage).sum := by
      intro l hl
      rw [List.map_map, List.map_map]
      refine List.sum_le_sum fun x hx => ?_
      exact Curve.damage_mono hc _ (key x (h' x (hl x hx)).1).2
    unfold damage
    rw [cyclesAt_eq d ha, cyclesAt_eq d hb]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by norm_num)))
      (Nat.cast_nonneg _)
    · exact sum_le _ fun x hx => List.mem_append_left _ hx
    · exact sum_le _ fun x hx => List.mem_append_right _ hx

/-! ### The checker's sum -/

theorem le_ceilDiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ ceilDiv a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h := Int.ediv_mul_le (-a) hb.ne'
  unfold ceilDiv
  have : a ≤ -(-a / b) * b := by linarith
  exact_mod_cast this

/-- The level bounds the corrected stress at the greatest factor, and is on the curve. -/
theorem level_spec (hd : d.Valid) {x y : ℤ} {j : ℕ} (h : level d.coeffs x y = some j) :
    meanOk d.mean (d.scaleHi / d.den * x) (d.scaleHi / d.den * y) ∧
      corrected d.mean d.isRange (d.scaleHi / d.den * x) (d.scaleHi / d.den * y) ≤
        ((j * d.curve.hi / grid : ℚ) : ℝ) ∧ j ≤ grid := by
  obtain ⟨_, _, _, hlo, hlh, hc, hm, _⟩ := hd
  have hD : (0 : ℝ) < d.den := by exact_mod_cast d.den_pos
  have hs : (0 : ℝ) < d.scaleHi := by exact_mod_cast hlo.trans_le hlh
  have hhi : (0 : ℝ) < d.curve.hi := by exact_mod_cast Curve.hi_pos hc
  have hG : (0 : ℝ) < grid := by norm_num [grid]
  unfold level at h
  generalize hQ : (if 0 < x + y then d.coeffs.q - d.coeffs.s * (x + y) else d.coeffs.q) = Q at h
  dsimp only at h
  split at h
  · rename_i hq
    split at h
    · rename_i hj
      simp only [Option.some.injEq] at h
      have hle := le_ceilDiv (a := d.coeffs.k * Rainflow.gap x y) hq
      have hgap : ((Rainflow.gap x y : ℤ) : ℝ) = |(x : ℝ) - y| := by
        rw [Rainflow.gap_eq_abs]; push_cast; rfl
      set J := ceilDiv (d.coeffs.k * Rainflow.gap x y) Q with hJ
      have hjJ : (J : ℝ) ≤ j := by
        have : J ≤ (j : ℤ) := by rw [← h]; exact Int.self_le_toNat _
        exact_mod_cast this
      have hjle : j ≤ grid := by rw [← h]; omega
      have hfin : ∀ S : ℝ, S * grid / d.curve.hi ≤ j → S ≤ ((j * d.curve.hi / grid : ℚ) : ℝ) := by
        intro S hS
        push_cast
        rw [div_le_iff₀ hhi] at hS
        rwa [le_div_iff₀ hG]
      set r : ℚ := (if d.isRange then 1 else 1 / 2) * d.scaleHi / d.den * grid / d.curve.hi with hr
      have hrR : (r : ℝ) = (if d.isRange then 1 else 1 / 2) * d.scaleHi / d.den * grid /
          d.curve.hi := by rw [hr]; split <;> push_cast <;> rfl
      have hrn : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
      have hrd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
      have habs : |(d.scaleHi : ℝ) / d.den * x - d.scaleHi / d.den * y| =
          d.scaleHi / d.den * |(x : ℝ) - y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (div_pos hs hD)]
      have hw : (if d.isRange = true then (2 : ℝ) else 1) / 2 =
          if d.isRange = true then 1 else 1 / 2 := by split <;> norm_num
      cases hmean : d.mean with
      | none =>
        have hcoef : d.coeffs = ⟨r.num, r.den, 0⟩ := by simp only [coeffs, hmean]; rfl
        refine ⟨trivial, hfin _ (le_trans (le_of_eq ?_) (hle.trans hjJ)), hjle⟩
        rw [hcoef] at hQ ⊢
        simp only [zero_mul, sub_zero, ite_self] at hQ
        rw [← hQ]
        simp only [corrected]
        rw [habs]
        push_cast
        have e2 : (r.num * |(x : ℝ) - y|) / r.den = r * |(x : ℝ) - y| := by
          rw [hrn]; ring
        rw [hgap, e2, hrR, ← hw]
        ring
      | goodman u =>
        have hu : (0 : ℝ) < u := by rw [hmean] at hm; exact_mod_cast (hm : 0 < u)
        set m : ℚ := d.scaleHi / (2 * d.den * u) with hmd
        have hmR : (m : ℝ) = d.scaleHi / (2 * d.den * u) := by rw [hmd]; push_cast; rfl
        have hmn : (m : ℝ) = m.num / m.den := by exact_mod_cast (Rat.num_div_den m).symm
        have hmd0 : (0 : ℝ) < m.den := by exact_mod_cast m.den_pos
        have hcoef : d.coeffs = ⟨r.num * m.den, r.den * m.den, r.den * m.num⟩ := by
          simp only [coeffs, hmean]; rfl
        have hsum : ((d.scaleHi : ℝ) / d.den * x + d.scaleHi / d.den * y) / 2 / u =
            m * (x + y) := by rw [hmR]; field_simp
        by_cases h0 : 0 < x + y
        · rw [ite_eq_left h0, hcoef] at hQ
          rw [hcoef, ← hQ] at hle
          rw [← hQ] at hq
          have hq' : (0 : ℝ) < r.den * m.den - r.den * m.num * (x + y) := by exact_mod_cast hq
          have h0' : (0 : ℝ) < (x : ℝ) + y := by exact_mod_cast h0
          have e : (r.den * m.den - r.den * m.num * (x + y) : ℝ) =
              r.den * m.den * (1 - m * (x + y)) := by rw [hmn]; field_simp
          have hpos : 0 < 1 - (m : ℝ) * (x + y) := by
            rw [e] at hq'
            exact pos_of_mul_pos_right hq' (by positivity)
          refine ⟨?_, hfin _ (le_trans (le_of_eq ?_) (hle.trans hjJ)), hjle⟩
          · change _ < (u : ℝ)
            rw [← hsum, sub_pos, div_lt_one hu] at hpos
            exact hpos
          · have hp : (0 : ℝ) < d.scaleHi / d.den * x + d.scaleHi / d.den * y := by
              rw [← mul_add]; exact mul_pos (div_pos hs hD) h0'
            simp only [corrected]
            rw [ite_eq_left hp, hsum, habs]
            push_cast
            rw [e, hgap]
            have e2 : (r.num * m.den * |(x : ℝ) - y|) / (r.den * m.den * (1 - m * (x + y))) =
                r * |(x : ℝ) - y| / (1 - m * (x + y)) := by
              rw [hrn]; field_simp
            rw [e2, hrR, ← hw]
            ring
        · rw [ite_eq_right h0, hcoef] at hQ
          rw [hcoef, ← hQ] at hle
          have h0' : (x : ℝ) + y ≤ 0 := by exact_mod_cast not_lt.mp h0
          have hp : (d.scaleHi : ℝ) / d.den * x + d.scaleHi / d.den * y ≤ 0 := by
            rw [← mul_add]
            exact mul_nonpos_of_nonneg_of_nonpos (div_pos hs hD).le h0'
          refine ⟨?_, hfin _ (le_trans (le_of_eq ?_) (hle.trans hjJ)), hjle⟩
          · change _ / 2 < (u : ℝ); linarith
          · simp only [corrected]
            rw [ite_eq_right (not_lt.mpr hp), habs]
            push_cast
            have e2 : (r.num * m.den * |(x : ℝ) - y|) / (r.den * m.den) = r * |(x : ℝ) - y| := by
              rw [hrn]; field_simp
            rw [hgap, e2, hrR, ← hw]
            ring
    · simp at h
  · simp at h

theorem unit_pos (hd : d.Valid) : 0 < d.unit := by
  obtain ⟨_, h1, _, _, _, _, _, h2⟩ := hd
  have : (0 : ℚ) < ((d.repeats * fineness : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos h1 (by norm_num [fineness])
  exact div_pos h2 this

/-- The units of a cycle bound its damage. -/
theorem cost_spec (hd : d.Valid) {x : ℤ × ℤ} {n : ℕ}
    (h : cost (d.units d.curve.lines) d.coeffs x = some n) :
    (meanOk d.mean (d.scaleHi / d.den * x.1) (d.scaleHi / d.den * x.2) ∧
      corrected d.mean d.isRange (d.scaleHi / d.den * x.1) (d.scaleHi / d.den * x.2) ≤
        d.curve.hi) ∧
      d.cycleDamage (d.scaleHi / d.den * x.1, d.scaleHi / d.den * x.2) ≤ n * d.unit := by
  unfold cost at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1, h2, h3⟩ := level_spec hd hj
  have hu := unit_pos hd
  have hu' : (0 : ℝ) < d.unit := by exact_mod_cast hu
  have hc := hd.2.2.2.2.2.1
  refine ⟨⟨h1, h2.trans ?_⟩, ?_⟩
  · have hG : (0 : ℝ) < grid := by norm_num [grid]
    have hhi : (0 : ℝ) ≤ d.curve.hi := by exact_mod_cast (Curve.hi_pos hc).le
    push_cast
    rw [div_le_iff₀ hG, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hhi
  · have hG : (0 : ℚ) < grid := by norm_num [grid]
    have h4 : (j : ℚ) * d.curve.hi / grid ≤ d.curve.hi := by
      rw [div_le_iff₀ hG, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (Curve.hi_pos hc).le
    refine (Curve.damage_mono hc _ h2).trans ((Curve.damage_le_perCycle hc _ _ h4).trans ?_)
    have : d.curve.perCycle d.curve.lines d.below (j * d.curve.hi / grid) ≤
        (d.units d.curve.lines j : ℚ) * d.unit := by
      rw [← div_le_iff₀ hu]
      unfold units
      refine Rat.le_ceil.trans ?_
      exact_mod_cast Int.self_le_toNat _
    exact_mod_cast this

theorem total_spec {f : ℕ → ℕ} {c : Coeffs} {l : List (ℤ × ℤ)} {n : ℕ}
    (h : total f c l = some n) : (∀ x ∈ l, ∃ m, cost f c x = some m) ∧
      ((l.map fun x => (cost f c x).getD 0).sum = n) := by
  rw [total, Par.map_eq] at h
  have key : ∀ (l : List (ℤ × ℤ)) (a n : ℕ),
      (l.map (cost f c)).foldl (fun a b => match a, b with
        | some a, some b => some (a + b)
        | _, _ => none) (some a) = some n →
      (∀ x ∈ l, ∃ m, cost f c x = some m) ∧
        a + (l.map fun x => (cost f c x).getD 0).sum = n := by
    intro l
    induction l with
    | nil => intro a n h; simp only [List.map_nil, List.foldl_nil, Option.some.injEq] at h; simp [h]
    | cons x l ih =>
      intro a n h
      rw [List.map_cons, List.foldl_cons] at h
      cases hx : cost f c x with
      | none =>
        rw [hx] at h
        have : ∀ l : List (Option ℕ), l.foldl (fun a b => match a, b with
            | some a, some b => some (a + b)
            | _, _ => none) (none : Option ℕ) = none := by
          intro l
          induction l with
          | nil => rfl
          | cons y l ih => rw [List.foldl_cons]; exact ih
        rw [this] at h
        simp at h
      | some m =>
        rw [hx] at h
        obtain ⟨h1, h2⟩ := ih _ _ h
        refine ⟨List.forall_mem_cons.mpr ⟨⟨m, hx⟩, h1⟩, ?_⟩
        rw [List.map_cons, List.sum_cons, hx, Option.getD_some, ← h2]
        omega
  obtain ⟨h1, h2⟩ := key l 0 n h
  exact ⟨h1, by omega⟩

/-- **The check bounds the damage for every factor in its range**: every cycle is inside the curve,
and the damage of all repeats is within the limit. -/
theorem damage_le (h : d.Check) {a : ℝ} (h1 : (d.scaleLo : ℝ) ≤ a) (h2 : a ≤ d.scaleHi) :
    d.Inside a ∧ d.damage a ≤ d.limit := by
  obtain ⟨hd, n, hn, hle⟩ := h
  have hlo : (0 : ℝ) < d.scaleLo := by exact_mod_cast hd.2.2.2.1
  have ha : 0 < a := hlo.trans_le h1
  have hs : (0 : ℝ) < d.scaleHi := ha.trans_le h2
  have hu : (0 : ℝ) < d.unit := by exact_mod_cast unit_pos hd
  suffices H : d.Inside d.scaleHi ∧ d.damage d.scaleHi ≤ d.limit from
    ⟨(damage_mono hd ha h2 H.1).1, (damage_mono hd ha h2 H.1).2.trans H.2⟩
  simp only [twice, twiceWith, Option.mem_def] at hn
  split at hn
  · rename_i A B hA hB
    simp only [Option.some.injEq] at hn
    obtain ⟨a1, a2⟩ := total_spec hA
    obtain ⟨b1, b2⟩ := total_spec hB
    have sum_le : ∀ l : List (ℤ × ℤ),
        (∀ x ∈ l, ∃ m, cost (d.units d.curve.lines) d.coeffs x = some m) →
        ((l.map (Prod.map (fun x : ℤ => (d.scaleHi : ℝ) / d.den * (x : ℝ))
          (fun x : ℤ => (d.scaleHi : ℝ) / d.den * (x : ℝ)))).map d.cycleDamage).sum ≤
        ((l.map fun x => (cost (d.units d.curve.lines) d.coeffs x).getD 0).sum : ℕ) *
          (d.unit : ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x l ih =>
        intro hl
        obtain ⟨m, hm⟩ := hl x List.mem_cons_self
        have ih := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, hm, Option.getD_some]
        push_cast at ih ⊢
        have := (cost_spec hd hm).2
        rw [add_mul]
        exact add_le_add this ih
    constructor
    · rw [Inside, cyclesAt_eq d hs]
      intro x hx
      rw [← List.map_append] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m, hm⟩ : ∃ m, cost (d.units d.curve.lines) d.coeffs y = some m := by
        rcases List.mem_append.mp hy with hy | hy
        · exact a1 y hy
        · exact b1 y hy
      exact (cost_spec hd hm).1
    · unfold damage
      rw [cyclesAt_eq d hs]
      have s1 := sum_le _ a1
      have s2 := sum_le _ b1
      rw [a2] at s1
      rw [b2] at s2
      have hR : (0 : ℝ) < d.repeats := by exact_mod_cast hd.2.1
      have hF : (0 : ℝ) < fineness := by norm_num [fineness]
      have hU : (d.repeats : ℝ) * d.unit * fineness = d.limit := by
        rw [unit]; push_cast; field_simp
      have hnle : (2 * A + B : ℝ) ≤ 2 * fineness := by rw [← hn] at hle; exact_mod_cast hle
      calc (d.repeats : ℝ) * (_ + _ / 2) ≤ d.repeats * (A * d.unit + B * d.unit / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hR.le
        _ = d.repeats * d.unit * ((2 * A + B) / 2) := by ring
        _ ≤ d.repeats * d.unit * fineness :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = d.limit := hU
  · simp at hn

end Data

end FatigueHistory

end Englib
