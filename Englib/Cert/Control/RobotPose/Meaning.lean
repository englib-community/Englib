/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotPose
public import Englib.Control.Robotics.Pose
public import Englib.Core.Parallel

/-!
# Accuracy of a robot: what a verified certificate means

## Main statements

* `Cert.VerifiedRobotPose.near`.
-/

@[expose] public section

open Englib.Robot

namespace Englib.Cert

/-- **In every pose, for every combination of the errors, every point is within the tolerance of
its target.** (`q` gives the value of each joint; joints that are not in the list are at 0.) -/
theorem VerifiedRobotPose.near (W : VerifiedRobotPose) {p : List ℚ × List (V3 ℚ)}
    (hp : p ∈ W.poses) {i : ℕ} {x : RobotPoint} {t : V3 ℚ} (hx : W.points[i]? = some x)
    (ht : p.2[i]? = some t) {q : ℕ → ℝ}
    (hq : ∀ j, |q j - p.1.getD j 0| ≤ W.errors.getD j 0) :
    ‖place q x.moves x.point.real - t.real‖ ≤ W.tolerance := by
  have h := W.ok
  rw [Par.map_eq, List.all_map, List.all_eq_true] at h
  have h := h p hp
  simp only [Function.comp_apply, id, robotPoseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, -⟩, h⟩ := h
  have hm : (⟨x.moves, x.point, t⟩ : Aim) ∈ robotAims W.points p.2 :=
    List.mem_iff_getElem?.2 ⟨i, by simp [robotAims, List.getElem?_zipWith, hx, ht]⟩
  exact Aim.dist_le hl (List.all_eq_true.1 h _ hm) hq

end Englib.Cert
