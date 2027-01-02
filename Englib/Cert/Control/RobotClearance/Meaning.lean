/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotClearance
public import Englib.Control.Robotics.Motion
public import Englib.Core.Parallel

/-!
# Robot clearance: what a verified certificate means

## Main statements

* `Cert.VerifiedRobotClearance.apart`, `Cert.VerifiedRobotClearance.within`.
-/

@[expose] public section

open Englib.Robot

namespace Englib.Cert

/-- A piece that passes has, at every time, a part that holds this time and passes. -/
lemma VerifiedRobotClearance.part (W : VerifiedRobotClearance) {p : List (List ℚ) × Cuts}
    (hp : p ∈ W.pieces) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    W.errors.length ≤ p.1.length ∧
    ∃ P : Part, P.joints = p.1 ∧ |t - P.m| ≤ P.h ∧ P.within W.limits = true ∧
      P.clear (W.bodies.map Body.prepare) (robotPairs W.clearance W.free W.bodies) W.errors =
        true := by
  have h := W.ok
  rw [Par.map_eq, List.all_map, List.all_eq_true] at h
  have h := h p hp
  simp only [Function.comp_apply, id, robotPieceOk] at h
  split at h
  · simp at h
  · rename_i l e
    obtain ⟨P, hP, hj, ht⟩ := exists_part e h0 h1
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, h⟩ := h
    have h := List.all_eq_true.1 h P hP
    rw [Bool.and_eq_true] at h
    exact ⟨hn, P, hj, ht, h.1, h.2⟩

/-- **At every time of every piece, two bodies that need a check keep the clearance**: no point of
one is nearer than `clearance` to a point of the other. This holds for **all values `q` of the
joints that are as near to the path as `jointErrors` says** (without it, for the path itself), so
also for a robot that is late, if its joints stay that near. `robotNeedsCheck` leaves out only the
pairs listed in `mayTouch`, pairs on the same frame, and pairs that do not move. -/
theorem VerifiedRobotClearance.apart (W : VerifiedRobotClearance) {p : List (List ℚ) × Cuts}
    (hp : p ∈ W.pieces) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {i j : ℕ} {a b : Body} (hij : i < j)
    (ha : W.bodies[i]? = some a) (hb : W.bodies[j]? = some b)
    (hn : robotNeedsCheck W.free a b = true)
    {q : ℕ → ℝ} (hq : ∀ k, |q k - joint p.1 t k| ≤ (W.errors.getD k 0 : ℚ))
    {X Y : E3} (hX : a.Holds q X) (hY : b.Holds q Y) :
    (W.clearance : ℝ) ≤ ‖X - Y‖ := by
  obtain ⟨hl, P, hj, ht, -, hc⟩ := W.part hp h0 h1
  rw [← hj] at hq hl
  have hmem : (⟨i, j, robotGap W.clearance a b⟩ : Pair) ∈
      robotPairs W.clearance W.free W.bodies := by
    refine List.mem_flatMap.2 ⟨(a, i), List.mem_zipIdx_iff_getElem?.2 ha, ?_⟩
    refine List.mem_filterMap.2 ⟨(b, j), ?_, by simp [hn]⟩
    refine List.mem_iff_getElem?.2 ⟨j - (i + 1), ?_⟩
    rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, List.getElem?_zipIdx, hb]
    simp
  refine clear_sound hc hmem ha hb ?_ ht hl hq hX hY
  have := ceil_real ((a.radius + b.radius + W.clearance) * grid)
  exact_mod_cast this

/-- **The path of every joint is within its limits at every time.** -/
theorem VerifiedRobotClearance.within (W : VerifiedRobotClearance) {p : List (List ℚ) × Cuts}
    (hp : p ∈ W.pieces) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {j : ℕ} {q : List ℚ} {l : ℚ × ℚ}
    (hq : p.1[j]? = some q) (hl : W.limits[j]? = some l) :
    (l.1 : ℝ) ≤ joint p.1 t j ∧ joint p.1 t j ≤ l.2 := by
  obtain ⟨-, P, hj, ht, hw, -⟩ := W.part hp h0 h1
  rw [← hj] at hq
  have h := within_sound hw hq hl ht
  rw [hj] at hq
  simpa [joint, List.getD_eq_getElem?_getD, hq] using h

end Englib.Cert
