/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotTorque
public import Englib.Cert.Control.RobotSpeed.Meaning
public import Englib.Control.Robotics.Torque

/-!
# The torques that a robot needs for a motion: what a verified certificate means

## Main statements

* `Cert.VerifiedRobotTorque.torque_le`, `Cert.RobotMassLink.masses_mass`,
  `Cert.RobotMassLink.masses_moments`.
-/

@[expose] public section

open Englib.Robot

namespace Englib.Cert

/-- **The masses that stand for a link have its mass and its centre.** -/
theorem RobotMassLink.masses_mass (l : RobotMassLink) :
    let W := fun f => weigh (l.masses.map fun e => (e.1, e.2.2)) f
    W (fun _ => 1) = l.mass ∧ W (fun p => p.x - l.centre.x) = 0 ∧
      W (fun p => p.y - l.centre.y) = 0 ∧ W (fun p => p.z - l.centre.z) = 0 := by
  have e : l.masses.map (fun e => (e.1, e.2.2)) = linkMasses l.mass l.centre l.inertia := by
    simp [RobotMassLink.masses, Function.comp_def]
  rw [e]
  exact linkMasses_mass _ _ _

/-- **The masses that stand for a link have its second moments**, and so its inertia. -/
theorem RobotMassLink.masses_moments (l : RobotMassLink) (h : l.ok = true) :
    let W := fun f => weigh (l.masses.map fun e => (e.1, e.2.2)) f
    let S := l.inertia.spread
    let c := l.centre
    W (fun p => (p.x - c.x) * (p.x - c.x)) = S.xx ∧ W (fun p => (p.x - c.x) * (p.y - c.y)) = S.xy ∧
    W (fun p => (p.x - c.x) * (p.z - c.z)) = S.xz ∧ W (fun p => (p.y - c.y) * (p.y - c.y)) = S.yy ∧
    W (fun p => (p.y - c.y) * (p.z - c.z)) = S.yz ∧
    W (fun p => (p.z - c.z) * (p.z - c.z)) = S.zz := by
  have e : l.masses.map (fun e => (e.1, e.2.2)) = linkMasses l.mass l.centre l.inertia := by
    simp [RobotMassLink.masses, Function.comp_def]
  rw [e]
  simp only [RobotMassLink.ok, Bool.and_eq_true] at h
  exact linkMasses_moments _ _ h.2

/-- **At every time of every piece, each joint needs at most its largest torque.** At the time `τ`
of a piece the joints have the values `joint p.joints (τ / p.time)`, the speeds `w` and the
accelerations `u`. `torque` is for the masses of all links; `Robot.power` says that these torques
give the change of their energy. -/
theorem VerifiedRobotTorque.torque_le (W : VerifiedRobotTorque) {p : RobotTimedPiece}
    (hp : p ∈ W.pieces) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ p.time) :
    ∃ (w : ℝ → ℕ → ℝ) (u : ℕ → ℝ),
      (∀ s j, HasDerivAt (fun s => joint p.joints (s / p.time) j) (w s j) s) ∧
      (∀ j, HasDerivAt (fun s => w s j) (u j) τ) ∧
      ∀ (j : ℕ) (l : ℚ), W.limits[j]? = some l → |torque (W.links.flatMap (·.masses)) W.gravity.real
        (joint p.joints (τ / p.time)) (w τ) u j| ≤ l := by
  have h := W.ok
  dsimp only at h
  rw [Par.map_eq, List.all_map, List.all_eq_true] at h
  have h := h p hp
  simp only [Function.comp_apply, id, robotTorquePiece, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, h⟩ := h
  have hT' : (0 : ℝ) < p.time := by exact_mod_cast hT
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s / p.time) (1 / (p.time : ℝ)) s :=
    fun s => (hasDerivAt_id s).div_const _
  refine ⟨fun s j => jointSpeed p.joints (s / p.time) j / p.time,
    fun j => jointAcceleration p.joints (τ / p.time) j / p.time ^ 2,
    fun s j => ((hasDerivAt_joint p.joints _ j).comp s (hd s)).congr_deriv (by ring),
    fun j => (((hasDerivAt_jointSpeed p.joints _ j).comp τ (hd τ)).div_const _).congr_deriv
      (by field_simp), fun j l hl => ?_⟩
  split at h
  · simp at h
  · rename_i parts e
    obtain ⟨P, hP, hj, ht⟩ := exists_part e (s := τ / p.time) (by positivity)
      ((div_le_one hT').2 h1)
    have b := strong_sound hT (List.all_eq_true.1 h P hP) hl ht
    rwa [hj] at b

end Englib.Cert
