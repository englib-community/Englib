/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Pose.Defs
public import Englib.Control.Robotics.Motion

/-!
# Where a robot can put its tool, with errors in every joint

A robot stops with a small error in every joint, and its links are not exactly as long as in the
drawing. How far can a point of the tool be from where it should be, for **every** combination of
these errors, and not only for some that were tried?

A length or a mounting angle with an error is a joint too: a slide or a hinge at 0 within its error.
Three points of the tool, not on a line, fix its direction as well as its place.

## Main definitions

* `Robot.Aim.reach`: the farthest that a point can be from its target.

## Main statements

* `Robot.Aim.dist_le`: **for every value of the joints within their errors, the point is within the
  tolerance of its target**, if the check passes.

## Limits

The bound adds the errors of the joints as if they all pushed the same way: it is never too small,
and it can be larger than the worst case. Bending, play and heat count only through the errors
given.

## Tags

robot, accuracy, tolerance, calibration, kinematics, pose

## Summary

- Contents: a point of a tool carried by joints that each have an error
- Results: its greatest distance from a target, for every combination of the errors

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

open Real

namespace Englib

namespace Robot

lemma reads_all {values errors : List ℚ} {q : ℕ → ℝ} (hl : values.length = errors.length)
    (h : ∀ j, |q j - values.getD j 0| ≤ errors.getD j 0) (j : ℕ) :
    Reads ((readAll values errors).getD j still) (q j) := by
  have h := h j
  simp only [readAll, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  by_cases hj : j < values.length
  · have e : (values.zip errors)[j]? = some (values[j], errors[j]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hl ▸ hj)⟩
    rw [e]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hl ▸ hj), Option.getD_some] at h
    exact reads_read h
  · have e : (values.zip errors)[j]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_zip]; omega
    rw [e]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hj),
      List.getElem?_eq_none (hl ▸ not_lt.1 hj), Option.getD_none] at h
    exact reads_read h

/-- **For every value of the joints within their errors, the point is within the tolerance of its
target.** -/
theorem Aim.dist_le {a : Aim} {values errors : List ℚ} {tolerance : ℚ}
    (hl : values.length = errors.length) (h : a.ok (readAll values errors) tolerance = true)
    {q : ℕ → ℝ} (hq : ∀ j, |q j - values.getD j 0| ≤ errors.getD j 0) :
    ‖place q a.moves a.point.real - a.target.real‖ ≤ tolerance := by
  have h1 := near_place (reads_all hl hq) a.moves a.point
  have h2 := onGrid_near a.target
  have h := of_decide_eq_true h
  simp only [Aim.reach] at h
  generalize (a.moves.map Move.prepare).foldr
    (fun m s => m.apply (fun j => (readAll values errors).getD j still) s)
      ⟨onGrid a.point, 2⟩ = s at h h1
  generalize place q a.moves a.point.real = X at h1 ⊢
  generalize onGrid a.target = t at h h2
  have hG : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  set d : V3 ℤ := ⟨s.p.x - t.x, s.p.y - t.y, s.p.z - t.z⟩ with hd
  obtain ⟨N0, N1⟩ := rootUp_spec (dot d d)
  have h3 : ‖s.p.onR - t.onR‖ ≤ rootUp (dot d d) := by
    refine norm_le_of_sq N0.le (le_trans (le_of_eq ?_) N1)
    simp only [hd, dot, V3.onR, PiLp.sub_apply, pt_zero, pt_one, pt_two]
    push_cast
    ring
  have e : (grid : ℝ) • (X - a.target.real) = ((grid : ℝ) • X - s.p.onR) + (s.p.onR - t.onR) -
      ((grid : ℝ) • a.target.real - t.onR) := by
    rw [smul_sub]; abel
  have h4 : (grid : ℝ) * ‖X - a.target.real‖ ≤ s.e + rootUp (dot d d) + 2 := by
    rw [← norm_smul_of_nonneg hG.le, e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le ((grid : ℝ) • X - s.p.onR) (s.p.onR - t.onR)
    have h1' : ‖(grid : ℝ) • X - s.p.onR‖ ≤ s.e := h1
    linarith
  have h5 : ((rootUp (dot d d) + s.e + 2 : ℤ) : ℝ) ≤ tolerance * (grid : ℝ) := by
    exact_mod_cast h
  push_cast at h5
  nlinarith [mul_comm (grid : ℝ) ‖X - a.target.real‖]

end Robot

end Englib
