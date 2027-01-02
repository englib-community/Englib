/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotSeparation
public import Englib.Control.Robotics.Separation

/-!
# Distance between a robot and a person: what a verified certificate means

## Main statements

* `Cert.VerifiedRobotSeparation.stops`, `Cert.VerifiedRobotSeparation.slows`,
  `Cert.VerifiedRobotSeparation.travel_le`.
-/

@[expose] public section

open Set Englib.Robot

namespace Englib.Cert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The speed that the robot slows to from field `i`: that of the next field, or 0. -/
def VerifiedRobotSeparation.next (W : VerifiedRobotSeparation) (i : ℕ) : ℚ :=
  ((W.fields[i + 1]?).map (·.field.speed)).getD 0

lemma robotBraking_get : ∀ {l : List RobotSlowing} {i : ℕ} {s : RobotSlowing} {r a : ℚ},
    robotBraking l = true → l[i]? = some s → s.brakes = some (r, a) →
      let next := ((l[i + 1]?).map (·.field.speed)).getD 0
      (0 ≤ next ∧ next ≤ s.field.speed) ∧ (0 ≤ r ∧ 0 < a) ∧
        s.field.time = slowTime r a s.field.speed next ∧
        s.field.travel = slowTravel r a s.field.speed next
  | [], _, _, _, _, _, hs, _ => by simp at hs
  | b :: l, 0, s, r, a, h, hs, hb => by
    obtain rfl : b = s := by simpa using hs
    cases l <;>
      simp only [robotBraking, hb, Bool.and_eq_true, decide_eq_true_eq] at h <;>
      simpa [and_assoc] using h.1
  | b :: l, i + 1, s, r, a, h, hs, hb => by
    have h' : robotBraking l = true := by
      unfold robotBraking at h
      rw [Bool.and_eq_true] at h
      exact h.2
    simpa using robotBraking_get (l := l) (i := i) h' (by simpa using hs) hb

/-- **The travel of a field that is not measured is proved from the braking**: a point of the robot
that reacts and slows as stated moves by at most `travel`, within `time`. -/
theorem VerifiedRobotSeparation.travel_le (W : VerifiedRobotSeparation) {i : ℕ} {s : RobotSlowing}
    (hs : W.fields[i]? = some s) {t a : ℚ} (hb : s.brakes = some (t, a)) {r : ℝ → E}
    (hr : Slows r s.field.speed (W.next i) a t) {x : ℝ} (hx : x ∈ Icc 0 (s.field.time : ℝ)) :
    ‖r x - r 0‖ ≤ s.field.travel := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := robotBraking_get W.braking hs hb
  change 0 ≤ W.next i at h1
  change W.next i ≤ _ at h2
  change _ = slowTime _ _ _ (W.next i) at h5
  change _ = slowTravel _ _ _ (W.next i) at h6
  rw [h5] at hx
  simp only [slowTime, Rat.cast_add, Rat.cast_div, Rat.cast_sub] at hx
  have := hr.norm_sub_le (by exact_mod_cast h4) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3) hx
  rw [h6]
  simp only [slowTravel]
  push_cast
  exact this

omit [NormedSpace ℝ E] in
/-- **From the nearest field, the robot stands still before the person is nearer than the
clearance.** At the time 0 the measured distance is that of the field, so the true one is at least
this minus the error. `p` is any point of the person, `r` any point of the robot. -/
theorem VerifiedRobotSeparation.stops (W : VerifiedRobotSeparation) {s : RobotSlowing}
    (hs : W.fields.getLast? = some s) {p r : ℝ → E}
    (hp : ∀ t ∈ Icc 0 (s.field.time : ℝ), ‖p t - p 0‖ ≤ W.person * t)
    (hr : ∀ t ∈ Icc 0 (s.field.time : ℝ), ‖r t - r 0‖ ≤ s.field.travel)
    (hd : (s.field.distance : ℝ) - W.error ≤ ‖p 0 - r 0‖) {t : ℝ}
    (ht : t ∈ Icc 0 (s.field.time : ℝ)) : (W.clearance : ℝ) ≤ ‖p t - r t‖ := by
  have h := (fieldsOk_last W.ok (f := s.field) (by simp [List.getLast?_map, hs])).2
  have h1 := dist_ge hp hr (by exact_mod_cast W.person_nonneg) hd ht
  have h2 : (W.clearance : ℝ) + W.error + (W.person * s.field.time + s.field.travel) ≤
      s.field.distance := by exact_mod_cast h
  linarith

omit [NormedSpace ℝ E] in
/-- **From every other field, the robot has the speed of the next one before the person is measured
there**: until then, the true distance is at least that of the next field plus the error. -/
theorem VerifiedRobotSeparation.slows (W : VerifiedRobotSeparation) {i : ℕ} {s n : RobotSlowing}
    (hs : W.fields[i]? = some s) (hn : W.fields[i + 1]? = some n) {p r : ℝ → E}
    (hp : ∀ t ∈ Icc 0 (s.field.time : ℝ), ‖p t - p 0‖ ≤ W.person * t)
    (hr : ∀ t ∈ Icc 0 (s.field.time : ℝ), ‖r t - r 0‖ ≤ s.field.travel)
    (hd : (s.field.distance : ℝ) - W.error ≤ ‖p 0 - r 0‖) {t : ℝ}
    (ht : t ∈ Icc 0 (s.field.time : ℝ)) : (n.field.distance : ℝ) + W.error ≤ ‖p t - r t‖ := by
  have h := (fieldsOk_next W.ok (i := i) (f := s.field) (g := n.field) (by simp [hs])
    (by simp [hn])).2
  have h1 := dist_ge hp hr (by exact_mod_cast W.person_nonneg) hd ht
  have h2 : (n.field.distance : ℝ) + 2 * W.error + (W.person * s.field.time + s.field.travel) ≤
      s.field.distance := by exact_mod_cast h
  linarith

end Englib.Cert
