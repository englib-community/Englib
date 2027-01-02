/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotInertia
public import Englib.Control.Robotics.Inertia

/-!
# Mass and inertia of robot links: what a verified certificate means

## Main statements

* `Cert.VerifiedRobotInertia.exists_body`, `Cert.RobotLink.not_body_of_miss`.
-/

@[expose] public section

open Englib.Robot

namespace Englib.Cert

/-- **Each link has the mass, the centre of mass and the inertia of a body that can exist**: some
masses, none of them negative, have these values. -/
theorem VerifiedRobotInertia.exists_body (W : VerifiedRobotInertia) {l : RobotLink}
    (hl : l ∈ W.links) : 0 < l.mass ∧ ∃ L, IsBody L l.mass l.centre l.inertia := by
  have h := List.all_eq_true.1 W.ok l hl
  simp only [RobotLink.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, (exists_body_iff h.1.1 _ _).2 h.1.2⟩

/-- **A refusal is right**: when a link with a positive mass fails, no body within its box has its
mass, centre and inertia (without a box: no body at all). -/
theorem RobotLink.not_body_of_miss {l : RobotLink} (h : l.ok = false) (hm : 0 < l.mass)
    {L : List (ℝ × V3 ℝ)} (hL : IsBody L l.mass l.centre l.inertia) :
    ∃ b, l.box = some b ∧ ¬ ∀ p ∈ L, ((b.1.x : ℝ) ≤ p.2.x ∧ p.2.x ≤ b.2.x) ∧
      ((b.1.y : ℝ) ≤ p.2.y ∧ p.2.y ≤ b.2.y) ∧ ((b.1.z : ℝ) ≤ p.2.z ∧ p.2.z ≤ b.2.z) := by
  have h1 := (exists_body_iff hm l.centre l.inertia).1 ⟨L, hL⟩
  cases hb : l.box with
  | none => simp [RobotLink.ok, hm, h1, hb] at h
  | some b =>
    refine ⟨b, rfl, fun hp => ?_⟩
    simp [RobotLink.ok, hm, h1, hb, inBox_of_isBody hm hL hp] at h

end Englib.Cert
