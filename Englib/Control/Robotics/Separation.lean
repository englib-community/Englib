/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Separation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The distance between a robot and a person

A robot slows down, or stops, when somebody comes near. Both move while it reacts and brakes. How
near can they be when it has slowed down?

## Main definitions

* `Robot.Slows`: a point moves at most at a speed `v` during the reaction, and then brakes to `w`.

## Main statements

* `Robot.Slows.norm_sub_le`: the point moves by at most `v t + (v² - w²) / (2 a)`, proved from its
  speed.
* `Robot.dist_ge`: **while the robot slows, no point of the person is nearer to a point of the robot
  than the distance at the start minus what both can move**.
* `Robot.fieldsOk_last`, `Robot.fieldsOk_next`: what the check says about each field.

## Limits

This is the physics only. The speed of a person, the reaction time and the braking are inputs: take
them from measurements and from the standards for robots. It is no formula of a standard, and no
claim that a robot is safe.

## Tags

robot, person, distance, speed, stopping, braking, separation

## Summary

- Contents: a robot that slows in steps while a person comes nearer
- Results: the least distance between them until the robot has slowed down or stopped

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

open Set

namespace Englib

namespace Robot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point `r` moves at most at the speed `v` until `reaction`, and then loses at least `a` of
its speed per unit of time, until it has the speed `w`. -/
def Slows (r : ℝ → E) (v w a reaction : ℝ) : Prop :=
  ∃ r' : ℝ → E, ∀ t ∈ Icc 0 (reaction + (v - w) / a), HasDerivAt r (r' t) t ∧
    (t ≤ reaction → ‖r' t‖ ≤ v) ∧ (reaction ≤ t → ‖r' t‖ ≤ v - a * (t - reaction))

/-- **How far a point moves while it slows**, proved from its speed. -/
theorem Slows.norm_sub_le {r : ℝ → E} {v w a reaction : ℝ} (h : Slows r v w a reaction)
    (ha : 0 < a) (hw : 0 ≤ w) (hv : w ≤ v) (hr : 0 ≤ reaction) {t : ℝ}
    (ht : t ∈ Icc 0 (reaction + (v - w) / a)) :
    ‖r t - r 0‖ ≤ v * reaction + (v * v - w * w) / (2 * a) := by
  obtain ⟨r', h⟩ := h
  have hb : 0 ≤ (v - w) / a := div_nonneg (by linarith) ha.le
  have hq : 0 ≤ (v * v - w * w) / (2 * a) := div_nonneg (by nlinarith) (by linarith)
  -- during the reaction
  have first : ∀ s ∈ Icc 0 reaction, ‖r s - r 0‖ ≤ v * s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => r s - r 0)
      (f' := r') (B := fun s => v * s) (B' := fun _ => v) ?_ ?_ (by simp) ?_ ?_
    · exact fun s hs => (((h s ⟨hs.1, by linarith [hs.2]⟩).1.sub_const _).continuousAt
        ).continuousWithinAt
    · exact fun s hs => ((h s ⟨hs.1, by linarith [hs.2]⟩).1.sub_const _).hasDerivWithinAt
    · exact fun s => by simpa using (hasDerivAt_id s).const_mul v
    · exact fun s hs => (h s ⟨hs.1, by linarith [hs.2]⟩).2.1 hs.2.le
  rcases le_total t reaction with h1 | h1
  · have := first t ⟨ht.1, h1⟩
    nlinarith [mul_le_mul_of_nonneg_left h1 (hw.trans hv)]
  -- while braking
  have second : ∀ s ∈ Icc reaction (reaction + (v - w) / a), ‖r s - r 0‖ ≤
      v * reaction + (v * (s - reaction) - a * (s - reaction) ^ 2 / 2) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => r s - r 0)
      (f' := r') (B' := fun s => v - a * (s - reaction)) ?_ ?_ ?_ ?_ ?_
    · exact fun s hs => (((h s ⟨hr.trans hs.1, hs.2⟩).1.sub_const _).continuousAt
        ).continuousWithinAt
    · exact fun s hs => ((h s ⟨hr.trans hs.1, hs.2.le⟩).1.sub_const _).hasDerivWithinAt
    · simpa using first reaction ⟨hr, le_rfl⟩
    · intro s
      have d := (hasDerivAt_id s).sub_const reaction
      refine (((d.const_mul v).sub (((d.pow 2).const_mul a).div_const 2)).const_add
        (v * reaction)).congr_deriv ?_
      simp; ring
    · exact fun s hs => (h s ⟨hr.trans hs.1, hs.2.le⟩).2.2 hs.1
  refine (second t ⟨h1, ht.2⟩).trans (add_le_add le_rfl ?_)
  have h2 : a * (t - reaction) ≤ v - w := by
    have := ht.2
    rw [← sub_le_iff_le_add', le_div_iff₀ ha] at this
    linarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_self_le_mul_self hw (by linarith : w ≤ v - a * (t - reaction))]

omit [NormedSpace ℝ E] in
/-- **While the robot slows, a point of the person and a point of the robot stay apart**: they lose
at most what both can move. `p` and `r` are the two points, `d` their distance at the start,
`person` the largest speed of the person. -/
theorem dist_ge {p r : ℝ → E} {person d time travel : ℝ}
    (hp : ∀ t ∈ Icc 0 time, ‖p t - p 0‖ ≤ person * t) (hr : ∀ t ∈ Icc 0 time, ‖r t - r 0‖ ≤ travel)
    (hs : 0 ≤ person) (hd : d ≤ ‖p 0 - r 0‖) {t : ℝ} (ht : t ∈ Icc 0 time) :
    d - (person * time + travel) ≤ ‖p t - r t‖ := by
  have h1 := hp t ht
  have h2 := hr t ht
  have h3 : ‖p 0 - r 0‖ ≤ ‖p t - r t‖ + ‖p t - p 0‖ + ‖r t - r 0‖ := by
    have e : p 0 - r 0 = (p t - r t) - (p t - p 0) + (r t - r 0) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have h4 := mul_le_mul_of_nonneg_left ht.2 hs
  linarith

/-- The last field: the robot has stopped before the person is nearer than the clearance. -/
lemma fieldsOk_last {person error clearance : ℚ} : ∀ {l : List Field} {f : Field},
    fieldsOk person error clearance l = true → l.getLast? = some f →
      0 ≤ f.time ∧ clearance + error + f.loss person ≤ f.distance
  | [], _, _, hf => by simp at hf
  | [g], f, h, hf => by
    obtain rfl : g = f := by simpa using hf
    simpa [fieldsOk] using h
  | g :: g' :: l, f, h, hf => by
    simp only [fieldsOk, Bool.and_eq_true] at h
    exact fieldsOk_last (l := g' :: l) h.2 (by simpa using hf)

/-- A field before the last: the robot has slowed down before the person reaches the next one. -/
lemma fieldsOk_next {person error clearance : ℚ} : ∀ {l : List Field} {i : ℕ} {f g : Field},
    fieldsOk person error clearance l = true → l[i]? = some f → l[i + 1]? = some g →
      0 ≤ f.time ∧ g.distance + 2 * error + f.loss person ≤ f.distance
  | [], _, _, _, _, hf, _ => by simp at hf
  | [_], i, _, _, _, _, hg => by simp at hg
  | a :: b :: l, 0, f, g, h, hf, hg => by
    obtain rfl : a = f := by simpa using hf
    obtain rfl : b = g := by simpa using hg
    simp only [fieldsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | a :: b :: l, i + 1, f, g, h, hf, hg => by
    simp only [fieldsOk, Bool.and_eq_true] at h
    exact fieldsOk_next (l := b :: l) h.2 (by simpa using hf) (by simpa using hg)

end Robot

end Englib
