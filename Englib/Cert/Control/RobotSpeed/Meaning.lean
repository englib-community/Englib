/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotSpeed
public import Englib.Control.Robotics.Speed
public import Englib.Core.Parallel

/-!
# Speeds of a robot: what a verified certificate means

## Main statements

* `Cert.VerifiedRobotSpeed.speed_le`, `Cert.VerifiedRobotSpeed.joint_speed_le`,
  `Cert.VerifiedRobotSpeed.joint_acceleration_le`.
-/

@[expose] public section

open Englib.Robot

namespace Englib.Cert

/-- A piece that passes takes some time, and has at every time a part that holds this time and
passes. -/
lemma VerifiedRobotSpeed.part (W : VerifiedRobotSpeed) {p : RobotTimedPiece} (hp : p ∈ W.pieces)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ p.time) :
    (0 : ℝ) < p.time ∧ ∃ P : Part, P.joints = p.joints ∧ |τ / p.time - P.m| ≤ P.h ∧
      robotSpeedPart W.points W.speeds W.accelerations p.time P = true := by
  have h := W.ok
  rw [Par.map_eq, List.all_map, List.all_eq_true] at h
  have h := h p hp
  simp only [Function.comp_apply, id, robotSpeedPiece, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, h⟩ := h
  have hT : (0 : ℝ) < p.time := by exact_mod_cast hT
  refine ⟨hT, ?_⟩
  split at h
  · simp at h
  · rename_i l e
    obtain ⟨P, hP, hj, ht⟩ := exists_part e (s := τ / p.time) (by positivity)
      ((div_le_one hT).2 h1)
    exact ⟨P, hj, ht, List.all_eq_true.1 h P hP⟩

/-- **At every time of every piece, each point has a velocity, and its size is at most the limit of
the point.** The time `τ` runs from 0 to the time that the piece takes. -/
theorem VerifiedRobotSpeed.speed_le (W : VerifiedRobotSpeed) {p : RobotTimedPiece}
    (hp : p ∈ W.pieces) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ p.time) {x : RobotSpeedPoint}
    (hx : x ∈ W.points) :
    ∃ V : E3, HasDerivAt (fun s => place (joint p.joints (s / p.time)) x.moves x.point.real) V τ ∧
      ‖V‖ ≤ x.speed := by
  obtain ⟨hT, P, hj, ht, h⟩ := W.part hp h0 h1
  simp only [robotSpeedPart, Bool.and_eq_true] at h
  obtain ⟨V, hV, hn⟩ := slow_sound h.1.1 (List.mem_map.2 ⟨x, hx, rfl⟩) ht
  rw [hj] at hV
  have hd : HasDerivAt (fun s : ℝ => s / p.time) (1 / (p.time : ℝ)) τ :=
    (hasDerivAt_id τ).div_const _
  have k := hV.scomp τ hd
  refine ⟨(1 / (p.time : ℝ)) • V, k, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_eq_div, div_le_iff₀ hT]
  exact_mod_cast hn

/-- **The speed of every joint is within its limit at every time.** -/
theorem VerifiedRobotSpeed.joint_speed_le (W : VerifiedRobotSpeed) {p : RobotTimedPiece}
    (hp : p ∈ W.pieces) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ p.time) {j : ℕ} {q : List ℚ} {l : ℚ}
    (hq : p.joints[j]? = some q) (hl : W.speeds[j]? = some l) :
    HasDerivAt (fun s => joint p.joints (s / p.time) j)
      (jointSpeed p.joints (τ / p.time) j / p.time) τ ∧
      |jointSpeed p.joints (τ / p.time) j / p.time| ≤ l := by
  obtain ⟨hT, P, hj, ht, h⟩ := W.part hp h0 h1
  simp only [robotSpeedPart, Bool.and_eq_true] at h
  have b := bounded_sound (l := l * p.time) h.1.2 (hj ▸ hq) (by simp [hl]) ht
  have hd : HasDerivAt (fun s : ℝ => s / p.time) (1 / (p.time : ℝ)) τ :=
    (hasDerivAt_id τ).div_const _
  refine ⟨((hasDerivAt_joint p.joints _ j).comp τ hd).congr_deriv (by ring), ?_⟩
  rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
  simpa [jointSpeed, List.getD_eq_getElem?_getD, hq] using b

/-- **The acceleration of every joint is within its limit at every time of a piece.** -/
theorem VerifiedRobotSpeed.joint_acceleration_le (W : VerifiedRobotSpeed) {p : RobotTimedPiece}
    (hp : p ∈ W.pieces) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ p.time) {j : ℕ} {q : List ℚ} {l : ℚ}
    (hq : p.joints[j]? = some q) (hl : W.accelerations[j]? = some l) :
    ∃ a : ℝ, HasDerivAt (fun s => jointSpeed p.joints (s / p.time) j / p.time) a τ ∧ |a| ≤ l := by
  obtain ⟨hT, P, hj, ht, h⟩ := W.part hp h0 h1
  simp only [robotSpeedPart, Bool.and_eq_true] at h
  have b := bounded_sound (l := l * (p.time * p.time)) h.2 (hj ▸ hq) (by simp [hl]) ht
  have hd : HasDerivAt (fun s : ℝ => s / p.time) (1 / (p.time : ℝ)) τ :=
    (hasDerivAt_id τ).div_const _
  refine ⟨_, ((hasDerivAt_evalP (τ / p.time) (diffP (p.joints.getD j []))).comp τ hd).div_const
    (p.time : ℝ), ?_⟩
  simp only [ite_true, Rat.cast_mul] at b
  rw [List.getD_eq_getElem?_getD, hq, Option.getD_some, mul_one_div, div_div, abs_div,
    abs_of_pos (mul_pos hT hT), div_le_iff₀ (mul_pos hT hT)]
  exact b

end Englib.Cert
