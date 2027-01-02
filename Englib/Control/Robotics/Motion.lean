/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Motion.Defs
public import Englib.Core.Elementary.Trig
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bodies carried by joints, and their clearance over a motion

A robot is a chain of changes of frame: fixed shifts and turns, and joints that turn or slide. A
body is every point within a radius of the convex hull of some corners: two corners make a capsule.
The joints follow polynomials of the time. The question: how near do two bodies come, at **any**
time, and not only at the times that were looked at?

## Main definitions

* `Robot.place`: where the joints carry a point.
* `Robot.Body.Holds`: the points of a body.
* `Robot.Part.clear`, `Robot.pieceParts`: the check.

## Main statements

* `Robot.near_place`: **a point computed on the grid is as near to the true one as its error says,
  for every joint value within its reading**.
* `Robot.clear_sound`: **if the check passes, two bodies of a pair keep their clearance at every
  time of the part**.
* `Robot.exists_part`: **the parts cover every time of the piece**.

## Implementation notes

The checker places each corner once per part of the motion, at the middle of the part, and adds to
its error how far each joint can carry it during the part (its distance from the axis of the joint
times the angle). A plane between the two sets of corners, farther from both than these errors, then
separates the bodies at every time of the part. Everything is computed on whole numbers.

Rigid bodies. How far each joint can be from its path is an input (`errors`).

## Tags

robot, kinematics, collision, clearance, capsule, trajectory

## Summary

- Contents: chains of turning and sliding joints; capsules and boxes that they carry
- Results: clearance of two bodies at every time of a polynomial motion

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

open Real

namespace Englib

namespace Robot

/-- Space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point with the given coordinates. -/
noncomputable def pt (x y z : ℝ) : E3 := !₂[x, y, z]

/-- A point given by fractions. -/
noncomputable def V3.real (v : V3 ℚ) : E3 := pt v.x v.y v.z

/-- The point after a turn by `θ` about an axis (right-handed). -/
noncomputable def turnBy (a : Axis) (θ : ℝ) (p : E3) : E3 :=
  match a with
  | .x => pt (p 0) (cos θ * p 1 - sin θ * p 2) (sin θ * p 1 + cos θ * p 2)
  | .y => pt (cos θ * p 0 + sin θ * p 2) (p 1) (cos θ * p 2 - sin θ * p 0)
  | .z => pt (cos θ * p 0 - sin θ * p 1) (sin θ * p 0 + cos θ * p 1) (p 2)

/-- The point after a slide by `d` along an axis. -/
noncomputable def slideBy (a : Axis) (d : ℝ) (p : E3) : E3 :=
  match a with
  | .x => pt (p 0 + d) (p 1) (p 2)
  | .y => pt (p 0) (p 1 + d) (p 2)
  | .z => pt (p 0) (p 1) (p 2 + d)

/-- One change of frame, `q j` being the value of joint `j` (an angle in radians or a length). -/
noncomputable def Move.act (q : ℕ → ℝ) (m : Move) (p : E3) : E3 :=
  match m with
  | .shift v => pt (p 0 + v.x) (p 1 + v.y) (p 2 + v.z)
  | .turn a t => turnBy a t p
  | .hinge a j => turnBy a (q j) p
  | .slide a j => slideBy a (q j) p

/-- **Where the joints carry a point** that is given in the frame reached by the moves. -/
noncomputable def place (q : ℕ → ℝ) (ms : List Move) (p : E3) : E3 :=
  ms.foldr (fun m x => m.act q x) p

/-- **The points of a body** when the joints have the values `q`: those within the radius of the
placed convex hull of the corners. -/
def Body.Holds (b : Body) (q : ℕ → ℝ) (X : E3) : Prop :=
  ∃ p ∈ convexHull ℝ {c | ∃ v ∈ b.points, c = v.real}, ‖X - place q b.moves p‖ ≤ b.radius

/-! ### Coordinates -/

@[simp] lemma pt_zero (x y z : ℝ) : pt x y z 0 = x := rfl
@[simp] lemma pt_one (x y z : ℝ) : pt x y z 1 = y := rfl
@[simp] lemma pt_two (x y z : ℝ) : pt x y z 2 = z := rfl

lemma ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

lemma norm_sq3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

lemma norm_le_of_sq {p : E3} {r : ℝ} (hr : 0 ≤ r) (h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2) :
    ‖p‖ ≤ r := by
  rw [← norm_sq3] at h
  exact (sq_le_sq₀ (norm_nonneg _) hr).1 h

/-- A turn keeps lengths. -/
lemma norm_turnBy (a : Axis) (θ : ℝ) (p : E3) : ‖turnBy a θ p‖ = ‖p‖ := by
  have h : ‖turnBy a θ p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq3, norm_sq3]
    have := sin_sq_add_cos_sq θ
    cases a <;> simp only [turnBy, pt_zero, pt_one, pt_two]
    · linear_combination (p 1 ^ 2 + p 2 ^ 2) * this
    · linear_combination (p 0 ^ 2 + p 2 ^ 2) * this
    · linear_combination (p 0 ^ 2 + p 1 ^ 2) * this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- A change of frame keeps straight lines and the shares along them. -/
lemma act_affine (q : ℕ → ℝ) (m : Move) (x y : E3) {a b : ℝ} (h : a + b = 1) :
    m.act q (a • x + b • y) = a • m.act q x + b • m.act q y := by
  have hb : b = 1 - a := by linarith
  subst hb
  rcases m with v | ⟨_ | _ | _, t⟩ | ⟨_ | _ | _, j⟩ | ⟨_ | _ | _, j⟩ <;>
    (refine ext3 ?_ ?_ ?_ <;> simp [Move.act, turnBy, slideBy] <;> ring)

lemma place_affine (q : ℕ → ℝ) (ms : List Move) (x y : E3) {a b : ℝ} (h : a + b = 1) :
    place q ms (a • x + b • y) = a • place q ms x + b • place q ms y := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change m.act q (place q ms _) = a • m.act q (place q ms x) + b • m.act q (place q ms y)
    rw [ih, act_affine q m _ _ h]

/-! ### Readings -/

/-- What a reading says about a value: the cosine and sine are within `d` of `(c, s)`, and the value
in grid units within `off` of `mid`. -/
def Reads (r : Reading) (v : ℝ) : Prop :=
  0 ≤ r.d ∧ (cos v * 2 ^ trigBits - r.c) ^ 2 + (sin v * 2 ^ trigBits - r.s) ^ 2 ≤ (r.d : ℝ) ^ 2 ∧
    |v * grid - r.mid| ≤ r.off

/-- The chord is at most the angle. -/
lemma chord_le (a b : ℝ) : (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 ≤ (a - b) ^ 2 := by
  have h1 : (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 = 2 * (1 - cos (a - b)) := by
    rw [cos_sub]
    linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq b
  have h2 := one_sub_sq_div_two_le_cos (x := a - b)
  linarith

lemma floor_real (x : ℚ) : ((x.floor : ℤ) : ℝ) ≤ x ∧ (x : ℝ) < (x.floor : ℤ) + 1 := by
  have h1 : ((x.floor : ℤ) : ℚ) ≤ x := Int.floor_le x
  have h2 : x < ((x.floor : ℤ) : ℚ) + 1 := Int.lt_floor_add_one x
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma ceil_real (x : ℚ) : (x : ℝ) ≤ ((x.ceil : ℤ) : ℝ) := by
  have h := (floor_real (-x)).1
  rw [Rat.ceil_eq_neg_floor_neg]
  push_cast at h ⊢
  linarith

/-- The length of a sum of two pairs. -/
lemma pair_le {a b c d r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (h1 : a ^ 2 + b ^ 2 ≤ r ^ 2)
    (h2 : c ^ 2 + d ^ 2 ≤ t ^ 2) : (a + c) ^ 2 + (b + d) ^ 2 ≤ (r + t) ^ 2 := by
  have n1 : ‖pt a b 0‖ ≤ r := norm_le_of_sq hr (by simpa using h1)
  have n2 : ‖pt c d 0‖ ≤ t := norm_le_of_sq ht (by simpa using h2)
  have n3 := (norm_add_le (pt a b 0) (pt c d 0)).trans (add_le_add n1 n2)
  have := pow_le_pow_left₀ (norm_nonneg _) n3 2
  rw [norm_sq3] at this
  simpa using this

/-- **A reading holds for every value within `w` of `m`.** -/
lemma reads_read {m w : ℚ} {v : ℝ} (h : |v - m| ≤ w) : Reads (read m w) v := by
  have hw : (0 : ℝ) ≤ w := (abs_nonneg _).trans h
  have hs := TrigBounds.abs_sin_sub_le m
  have hc := TrigBounds.abs_cos_sub_le m
  rw [← TrigBounds.sinApproxQ_eq] at hs
  rw [← TrigBounds.cosApproxQ_eq] at hc
  unfold TrigBounds.sinApproxQ at hs
  unfold TrigBounds.cosApproxQ at hc
  simp only [Reads, read]
  generalize TrigBounds.sinCosQ m = t at hs hc ⊢
  have es : (0 : ℝ) ≤ t.1.2 := (abs_nonneg _).trans hs
  have ec : (0 : ℝ) ≤ t.2.2 := (abs_nonneg _).trans hc
  have hT : (0 : ℝ) < 2 ^ trigBits := by positivity
  have hG : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  obtain ⟨c1, c2⟩ := floor_real (t.2.1 * ((2 ^ trigBits : ℕ) : ℚ))
  obtain ⟨s1, s2⟩ := floor_real (t.1.1 * ((2 ^ trigBits : ℕ) : ℚ))
  have d1 := ceil_real ((w + t.1.2 + t.2.2) * ((2 ^ trigBits : ℕ) : ℚ))
  obtain ⟨m1, m2⟩ := floor_real (m * (grid : ℚ))
  have o1 := ceil_real (w * (grid : ℚ))
  generalize (t.2.1 * ((2 ^ trigBits : ℕ) : ℚ)).floor = C at *
  generalize (t.1.1 * ((2 ^ trigBits : ℕ) : ℚ)).floor = S at *
  generalize ((w + t.1.2 + t.2.2) * ((2 ^ trigBits : ℕ) : ℚ)).ceil = D at *
  generalize (m * (grid : ℚ)).floor = M at *
  generalize (w * (grid : ℚ)).ceil = O at *
  push_cast at c1 c2 s1 s2 d1 m1 m2 o1 ⊢
  generalize (2 : ℝ) ^ trigBits = T at *
  have hD : (0 : ℝ) ≤ D := le_trans (by positivity) d1
  have bc : |cos m * T - C| ≤ t.2.2 * T + 1 := by
    have : |(cos m - t.2.1) * T| ≤ t.2.2 * T := by
      rw [abs_mul, abs_of_pos hT]; exact mul_le_mul_of_nonneg_right hc hT.le
    rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  have bs : |sin m * T - S| ≤ t.1.2 * T + 1 := by
    have : |(sin m - t.1.1) * T| ≤ t.1.2 * T := by
      rw [abs_mul, abs_of_pos hT]; exact mul_le_mul_of_nonneg_right hs hT.le
    rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  refine ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ D + 2), ?_, ?_⟩
  · have k1 : ((cos v - cos m) * T) ^ 2 + ((sin v - sin m) * T) ^ 2 ≤ ((w : ℝ) * T) ^ 2 := by
      have e := (chord_le v m).trans (sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2)
      nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg T)]
    have k2 : (cos m * T - C) ^ 2 + (sin m * T - S) ^ 2 ≤
        ((t.2.2 * T + 1) + (t.1.2 * T + 1)) ^ 2 := by
      have a1 := sq_le_sq' (abs_le.1 bc).1 (abs_le.1 bc).2
      have a2 := sq_le_sq' (abs_le.1 bs).1 (abs_le.1 bs).2
      have a3 : 0 ≤ (t.2.2 * T + 1) * (t.1.2 * T + 1) := by positivity
      nlinarith
    have k3 := pair_le (by positivity) (by positivity) k1 k2
    have k4 : (w : ℝ) * T + ((t.2.2 * T + 1) + (t.1.2 * T + 1)) ≤ D + 2 := by linarith
    have k5 := pow_le_pow_left₀ (by positivity) k4 2
    have e1 : (cos v - cos m) * T + (cos m * T - C) = cos v * T - C := by ring
    have e2 : (sin v - sin m) * T + (sin m * T - S) = sin v * T - S := by ring
    rw [e1, e2] at k3
    exact k3.trans k5
  · have : |(v - m) * grid| ≤ w * grid := by
      rw [abs_mul, abs_of_pos hG]; exact mul_le_mul_of_nonneg_right h hG.le
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]

/-! ### Points on the grid -/

/-- A point of the grid. -/
noncomputable def V3.onR (v : V3 ℤ) : E3 := pt v.x v.y v.z

/-- The point `X`, in grid units, is within the error of a spot. -/
def Near (s : Spot) (X : E3) : Prop := ‖(grid : ℝ) • X - s.p.onR‖ ≤ s.e

lemma cut_real (a : ℤ) : ((cut a : ℤ) : ℝ) * 2 ^ trigBits ≤ a ∧
    (a : ℝ) < ((cut a : ℤ) + 1) * 2 ^ trigBits := by
  have e : cut a = a / 2 ^ trigBits := Int.shiftRight_eq_div_pow a trigBits
  have hp : (0 : ℤ) < 2 ^ trigBits := by positivity
  have h1 := Int.ediv_mul_le a hp.ne'
  have h2 := Int.lt_ediv_add_one_mul_self a hp
  rw [e]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma rootUp_spec (n : ℤ) : (0 : ℝ) < rootUp n ∧ (n : ℝ) ≤ (rootUp n : ℝ) ^ 2 := by
  have h : n.toNat ≤ (Nat.sqrt n.toNat + 1) ^ 2 := (Nat.lt_succ_sqrt' n.toNat).le
  have h1 : n ≤ (rootUp n) ^ 2 := by
    unfold rootUp
    exact (Int.self_le_toNat n).trans (by exact_mod_cast h)
  have h2 : 0 < rootUp n := by unfold rootUp; positivity
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

/-- **The plane case**: turning whole numbers `u`, `v` with a reading instead of the true angle
misses by at most `turnCost`. -/
lemma turn_pair {r : Reading} {θ : ℝ} (hr : Reads r θ) (u v : ℤ) :
    0 ≤ (turnCost r u v : ℝ) ∧
    (cos θ * u - sin θ * v - cut (r.c * u - r.s * v)) ^ 2 +
      (sin θ * u + cos θ * v - cut (r.s * u + r.c * v)) ^ 2 ≤ (turnCost r u v : ℝ) ^ 2 := by
  obtain ⟨hd, hr, -⟩ := hr
  obtain ⟨R0, R1⟩ := rootUp_spec (u * u + v * v)
  obtain ⟨a1, a2⟩ := cut_real (r.c * u - r.s * v)
  obtain ⟨b1, b2⟩ := cut_real (r.s * u + r.c * v)
  obtain ⟨d1, d2⟩ := cut_real (r.d * rootUp (u * u + v * v))
  have hT : (0 : ℝ) < 2 ^ trigBits := by positivity
  have hd' : (0 : ℝ) ≤ r.d := by exact_mod_cast hd
  simp only [turnCost]
  generalize cut (r.c * u - r.s * v) = A at *
  generalize cut (r.s * u + r.c * v) = B at *
  generalize cut (r.d * rootUp (u * u + v * v)) = E at *
  generalize rootUp (u * u + v * v) = R at *
  push_cast at *
  generalize (2 : ℝ) ^ trigBits = T at *
  have hE : (r.d : ℝ) * R / T ≤ E + 1 := by rw [div_le_iff₀ hT]; linarith
  have hE0 : 0 ≤ (r.d : ℝ) * R / T := by positivity
  have k1 : ((cos θ * T - r.c) / T * u - (sin θ * T - r.s) / T * v) ^ 2 +
      ((sin θ * T - r.s) / T * u + (cos θ * T - r.c) / T * v) ^ 2 ≤ (r.d * R / T) ^ 2 := by
    have e : ((cos θ * T - r.c) / T * u - (sin θ * T - r.s) / T * v) ^ 2 +
        ((sin θ * T - r.s) / T * u + (cos θ * T - r.c) / T * v) ^ 2 =
        ((cos θ * T - r.c) ^ 2 + (sin θ * T - r.s) ^ 2) * (u * u + v * v) / T ^ 2 := by
      field_simp; ring
    rw [e, div_pow]
    gcongr
    rw [mul_pow]
    exact mul_le_mul hr R1 (by nlinarith [mul_self_nonneg (u : ℝ), mul_self_nonneg (v : ℝ)])
      (by positivity)
  have f1 : ((r.c * u - r.s * v) / T - A) ^ 2 + ((r.s * u + r.c * v) / T - B) ^ 2 ≤
      (2 : ℝ) ^ 2 := by
    have g1 : 0 ≤ (r.c * u - r.s * v) / T - A := by rw [sub_nonneg, le_div_iff₀ hT]; exact a1
    have g2 : (r.c * u - r.s * v) / T - A ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hT]; linarith
    have g3 : 0 ≤ (r.s * u + r.c * v) / T - B := by rw [sub_nonneg, le_div_iff₀ hT]; exact b1
    have g4 : (r.s * u + r.c * v) / T - B ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hT]; linarith
    nlinarith
  have k := pair_le hE0 (by norm_num) k1 f1
  have e1 : (cos θ * T - r.c) / T * u - (sin θ * T - r.s) / T * v +
      ((r.c * u - r.s * v) / T - A) = cos θ * u - sin θ * v - A := by field_simp; ring
  have e2 : (sin θ * T - r.s) / T * u + (cos θ * T - r.c) / T * v +
      ((r.s * u + r.c * v) / T - B) = sin θ * u + cos θ * v - B := by field_simp; ring
  rw [e1, e2] at k
  exact ⟨by linarith, k.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)⟩

/-- A spot after a move whose miss is `E`. -/
lemma near_of_split {s : Spot} {X Y Z E : E3} {k : ℤ} {n : V3 ℤ} (h : Near s X)
    (hY : ‖Y‖ = ‖(grid : ℝ) • X - s.p.onR‖) (hE : ‖E‖ ≤ k)
    (e : (grid : ℝ) • Z - n.onR = Y + E) : Near ⟨n, s.e + k⟩ Z := by
  unfold Near at *
  simp only [e]
  push_cast
  exact (norm_add_le _ _).trans (add_le_add (hY ▸ h) hE)

/-- **A turn on the grid.** -/
lemma near_turn {s : Spot} {X : E3} (a : Axis) {r : Reading} {θ : ℝ} (h : Near s X)
    (hr : Reads r θ) : Near (s.turn a r) (turnBy a θ X) := by
  cases a
  · obtain ⟨k0, k⟩ := turn_pair hr s.p.y s.p.z
    refine near_of_split (E := pt 0 (cos θ * s.p.y - sin θ * s.p.z -
      cut (r.c * s.p.y - r.s * s.p.z)) (sin θ * s.p.y + cos θ * s.p.z -
      cut (r.s * s.p.y + r.c * s.p.z))) h (norm_turnBy .x θ _)
      (norm_le_of_sq k0 (by simpa using k)) ?_
    refine ext3 ?_ ?_ ?_ <;> simp [turnBy, V3.onR] <;> ring
  · obtain ⟨k0, k⟩ := turn_pair hr s.p.z s.p.x
    refine near_of_split (E := pt (sin θ * s.p.z + cos θ * s.p.x -
      cut (r.c * s.p.x + r.s * s.p.z)) 0 (cos θ * s.p.z - sin θ * s.p.x -
      cut (r.c * s.p.z - r.s * s.p.x))) h (norm_turnBy .y θ _)
      (norm_le_of_sq k0 (by
        rw [add_comm (r.s * s.p.z) (r.c * s.p.x)] at k
        simp only [pt_zero, pt_one, pt_two]; linarith)) ?_
    refine ext3 ?_ ?_ ?_ <;> simp [turnBy, V3.onR] <;> ring
  · obtain ⟨k0, k⟩ := turn_pair hr s.p.x s.p.y
    refine near_of_split (E := pt (cos θ * s.p.x - sin θ * s.p.y -
      cut (r.c * s.p.x - r.s * s.p.y)) (sin θ * s.p.x + cos θ * s.p.y -
      cut (r.s * s.p.x + r.c * s.p.y)) 0) h (norm_turnBy .z θ _)
      (norm_le_of_sq k0 (by simpa using k)) ?_
    refine ext3 ?_ ?_ ?_ <;> simp [turnBy, V3.onR] <;> ring

/-- **A slide on the grid.** -/
lemma near_slide {s : Spot} {X : E3} (a : Axis) {r : Reading} {v : ℝ} (h : Near s X)
    (hr : |v * grid - r.mid| ≤ r.off) : Near (s.slide a r) (slideBy a v X) := by
  have h0 : (0 : ℝ) ≤ r.off := (abs_nonneg _).trans hr
  have hq : (v * grid - r.mid) ^ 2 ≤ (r.off : ℝ) ^ 2 := sq_le_sq' (abs_le.1 hr).1 (abs_le.1 hr).2
  cases a
  · refine near_of_split (E := pt (v * grid - r.mid) 0 0) h rfl
      (norm_le_of_sq h0 (by simpa using hq)) ?_
    refine ext3 ?_ ?_ ?_ <;> simp only [slideBy, V3.onR, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, Int.cast_add] <;> ring
  · refine near_of_split (E := pt 0 (v * grid - r.mid) 0) h rfl
      (norm_le_of_sq h0 (by simpa using hq)) ?_
    refine ext3 ?_ ?_ ?_ <;> simp only [slideBy, V3.onR, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, Int.cast_add] <;> ring
  · refine near_of_split (E := pt 0 0 (v * grid - r.mid)) h rfl
      (norm_le_of_sq h0 (by simpa using hq)) ?_
    refine ext3 ?_ ?_ ?_ <;> simp only [slideBy, V3.onR, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, Int.cast_add] <;> ring

lemma onGrid_near (v : V3 ℚ) : ‖(grid : ℝ) • v.real - (onGrid v).onR‖ ≤ 2 := by
  obtain ⟨x1, x2⟩ := floor_real (v.x * grid)
  obtain ⟨y1, y2⟩ := floor_real (v.y * grid)
  obtain ⟨z1, z2⟩ := floor_real (v.z * grid)
  push_cast at x1 x2 y1 y2 z1 z2
  refine norm_le_of_sq (by norm_num) ?_
  simp only [V3.real, V3.onR, onGrid, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero,
    pt_one, pt_two]
  nlinarith

/-- **One change of frame on the grid.** -/
lemma near_apply {q : ℕ → ℝ} {r : ℕ → Reading} (hr : ∀ j, Reads (r j) (q j)) (m : Move)
    {s : Spot} {X : E3} (h : Near s X) : Near (m.prepare.apply r s) (m.act q X) := by
  cases m with
  | shift v =>
    refine near_of_split (E := (grid : ℝ) • v.real - (onGrid v).onR) (k := 2) h rfl
      (by simpa using onGrid_near v) ?_
    refine ext3 ?_ ?_ ?_ <;> simp [Move.act, V3.onR, V3.real] <;> ring
  | turn a t => exact near_turn a h (reads_read (by simp))
  | hinge a j => exact near_turn a h (hr j)
  | slide a j => exact near_slide a h (hr j).2.2

/-- **A point computed on the grid is as near to the true one as its error says**, for every value
of the joints within their readings. -/
theorem near_place {q : ℕ → ℝ} {r : ℕ → Reading} (hr : ∀ j, Reads (r j) (q j)) (ms : List Move)
    (v : V3 ℚ) : Near ((ms.map Move.prepare).foldr (fun m s => m.apply r s) ⟨onGrid v, 2⟩)
      (place q ms v.real) := by
  induction ms with
  | nil => simpa [Near, place] using onGrid_near v
  | cons m ms ih => exact near_apply hr m ih

/-! ### A plane between two bodies -/

/-- The scalar product with a whole direction. -/
noncomputable def along (n : V3 ℤ) (p : E3) : ℝ := n.x * p 0 + n.y * p 1 + n.z * p 2

lemma along_sub (n : V3 ℤ) (p q : E3) : along n (p - q) = along n p - along n q := by
  simp [along]; ring

lemma along_smul (n : V3 ℤ) (a : ℝ) (p : E3) : along n (a • p) = a * along n p := by
  simp [along]; ring

lemma along_onR (n p : V3 ℤ) : along n p.onR = dot n p := by
  simp [along, dot, V3.onR]

lemma abs_along_le (n : V3 ℤ) (p : E3) : |along n p| ≤ rootUp (dot n n) * ‖p‖ := by
  obtain ⟨h0, h⟩ := rootUp_spec (dot n n)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  simp only [along, dot]
  push_cast
  nlinarith [sq_nonneg ((n.x : ℝ) * p 1 - n.y * p 0), sq_nonneg ((n.x : ℝ) * p 2 - n.z * p 0),
    sq_nonneg ((n.y : ℝ) * p 2 - n.z * p 1)]

lemma foldl_min_le : ∀ (l : List ℤ) (a : ℤ), l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x
  | [], a => by simp
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_min_le l (min a b)
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

lemma le_foldl_max : ∀ (l : List ℤ) (a : ℤ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => by simp
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a b)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

/-- Every corner of the body has a spot near its place. -/
def Covers (l : List Spot) (b : Body) (q : ℕ → ℝ) : Prop :=
  ∀ v ∈ b.points, ∃ s ∈ l, Near s (place q b.moves v.real)

lemma covers_place {q : ℕ → ℝ} {r : ℕ → Reading} (hr : ∀ j, Reads (r j) (q j)) (b : Body) :
    Covers (b.prepare.place r) b q := by
  intro v hv
  refine ⟨_, List.mem_map.2 ⟨onGrid v, List.mem_map.2 ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
  exact near_place hr b.moves v

/-- A bound of `along n` at the placed corners holds at every placed point of their hull. -/
lemma hull_bound {b : Body} {q : ℕ → ℝ} {n : V3 ℤ} {σ c : ℝ}
    (h : ∀ v ∈ b.points, c ≤ σ * along n (place q b.moves v.real)) {p : E3}
    (hp : p ∈ convexHull ℝ {c | ∃ v ∈ b.points, c = v.real}) :
    c ≤ σ * along n (place q b.moves p) := by
  have hc : Convex ℝ {x : E3 | c ≤ σ * along n (place q b.moves x)} := by
    intro x hx y hy a d ha hd had
    have e : σ * along n (place q b.moves (a • x + d • y)) =
        a * (σ * along n (place q b.moves x)) + d * (σ * along n (place q b.moves y)) := by
      rw [place_affine q _ _ _ had]
      simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [e]
    calc c = a * c + d * c := by rw [← add_mul, had, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hd)
  refine convexHull_min ?_ hc hp
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

/-- **A plane between the corners keeps the bodies apart.** -/
theorem dist_of_splits {n : V3 ℤ} {gap : ℤ} {A B : List Spot} (h : splits n gap A B = true)
    {a b : Body} {q : ℕ → ℝ} (hA : Covers A a q) (hB : Covers B b q) {c : ℚ}
    (hgap : (a.radius + b.radius + c) * grid ≤ gap) {X Y : E3} (hX : a.Holds q X)
    (hY : b.Holds q Y) : (c : ℝ) ≤ ‖X - Y‖ := by
  obtain ⟨p, hp, hX⟩ := hX
  obtain ⟨p', hp', hY⟩ := hY
  have hG : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  obtain ⟨N0, -⟩ := rootUp_spec (dot n n)
  unfold splits at h
  simp only at h
  split at h
  swap
  · simp at h
  rename_i lo los hi his eA eB
  have h := of_decide_eq_true h
  have hlo : ∀ s ∈ A, los.foldl min lo ≤ dot n s.p - rootUp (dot n n) * s.e := by
    intro s hs
    have hm : dot n s.p - rootUp (dot n n) * s.e ∈ lo :: los := eA ▸ List.mem_map_of_mem hs
    rcases List.mem_cons.1 hm with e | hm
    · rw [e]; exact (foldl_min_le _ _).1
    · exact (foldl_min_le _ _).2 _ hm
  have hhi : ∀ s ∈ B, dot n s.p + rootUp (dot n n) * s.e ≤ his.foldl max hi := by
    intro s hs
    have hm : dot n s.p + rootUp (dot n n) * s.e ∈ hi :: his := eB ▸ List.mem_map_of_mem hs
    rcases List.mem_cons.1 hm with e | hm
    · rw [e]; exact (le_foldl_max _ _).1
    · exact (le_foldl_max _ _).2 _ hm
  generalize los.foldl min lo = L at *
  generalize his.foldl max hi = H at *
  have h' : (rootUp (dot n n) : ℝ) * gap ≤ L - H := by exact_mod_cast h
  -- the corners of `A` are beyond `L`, those of `B` before `H`
  have hp1 := hull_bound (n := n) (σ := grid) (c := L) (fun v hv => by
    obtain ⟨s, hs, hn⟩ := hA v hv
    have h1 : (L : ℝ) ≤ dot n s.p - rootUp (dot n n) * s.e := by exact_mod_cast hlo s hs
    have h2 := abs_along_le n ((grid : ℝ) • place q a.moves v.real - s.p.onR)
    rw [along_sub, along_smul, along_onR] at h2
    have h3 := mul_le_mul_of_nonneg_left hn N0.le
    linarith [(abs_le.1 h2).1]) hp
  have hp2 := hull_bound (n := n) (σ := -grid) (c := -H) (fun v hv => by
    obtain ⟨s, hs, hn⟩ := hB v hv
    have h1 : (dot n s.p : ℝ) + rootUp (dot n n) * s.e ≤ H := by exact_mod_cast hhi s hs
    have h2 := abs_along_le n ((grid : ℝ) • place q b.moves v.real - s.p.onR)
    rw [along_sub, along_smul, along_onR] at h2
    have h3 := mul_le_mul_of_nonneg_left hn N0.le
    linarith [(abs_le.1 h2).2]) hp'
  have hX1 := abs_along_le n (X - place q a.moves p)
  have hY1 := abs_along_le n (Y - place q b.moves p')
  have hXY := abs_along_le n (X - Y)
  rw [along_sub] at hX1 hY1 hXY
  have hX2 := mul_le_mul_of_nonneg_left hX N0.le
  have hY2 := mul_le_mul_of_nonneg_left hY N0.le
  have hg : ((a.radius : ℝ) + b.radius + c) * grid ≤ gap := by exact_mod_cast hgap
  have hg2 := mul_le_mul_of_nonneg_left hg N0.le
  have key : (rootUp (dot n n) : ℝ) * ((a.radius + b.radius + c) * grid) ≤
      (rootUp (dot n n) : ℝ) * ((a.radius + b.radius + ‖X - Y‖) * grid) := by
    have k1 := mul_le_mul_of_nonneg_left ((abs_le.1 hX1).1.trans' (neg_le_neg hX2)) hG.le
    have k2 := mul_le_mul_of_nonneg_left ((abs_le.1 hY1).2.trans hY2) hG.le
    have k3 := mul_le_mul_of_nonneg_left (abs_le.1 hXY).2 hG.le
    linarith
  have := le_of_mul_le_mul_right (le_of_mul_le_mul_left key N0) hG
  linarith

lemma exists_split {ps : List (V3 ℤ)} {gap : ℤ} {A B : List Spot}
    (h : apart ps gap A B = true) : ∃ n, splits n gap A B = true := by
  unfold apart at h
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨n, -, h⟩ | ⟨n, -, h⟩ <;> exact ⟨n, h⟩

/-! ### The motion -/

/-- The value of a polynomial (coefficients by rising powers). -/
noncomputable def evalP (p : List ℚ) (t : ℝ) : ℝ :=
  p.foldr (fun (a : ℚ) (s : ℝ) => (a : ℝ) + t * s) 0

lemma evalP_mulLin (m h : ℚ) (τ : ℝ) : ∀ (l : List ℚ) (c : ℚ),
    evalP (mulLin m h c l) τ = c + (m + h * τ) * evalP l τ
  | [], c => by simp [mulLin, evalP]
  | a :: l, c => by
    have ih := evalP_mulLin m h τ l (h * a)
    simp only [mulLin, evalP, List.foldr_cons] at ih ⊢
    rw [ih]; push_cast; ring

lemma evalP_recentre (m h : ℚ) (τ : ℝ) : ∀ p : List ℚ,
    evalP (recentre m h p) τ = evalP p (m + h * τ)
  | [] => rfl
  | c :: l => by rw [recentre, evalP_mulLin, evalP_recentre m h τ l]; rfl

lemma abs_evalP_le {τ : ℝ} (hτ : |τ| ≤ 1) : ∀ p : List ℚ, |evalP p τ| ≤ sizeSum p
  | [] => by simp [evalP, sizeSum]
  | a :: l => by
    have ih := abs_evalP_le hτ l
    have h1 : |τ * evalP l τ| ≤ sizeSum l := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ).trans ih
    have h2 : ((a.abs : ℚ) : ℝ) = |(a : ℝ)| := by rw [Rat.abs_eq_abs]; push_cast; rfl
    change |(a : ℝ) + τ * evalP l τ| ≤ ((a.abs + sizeSum l : ℚ) : ℝ)
    push_cast
    rw [h2]
    exact (abs_add_le _ _).trans (add_le_add le_rfl h1)

/-- **`around` holds the polynomial** at every time within `h` of `m`. -/
theorem around_spec {m h : ℚ} {t : ℝ} (ht : |t - m| ≤ h) (p : List ℚ) :
    |evalP p t - (around m h p).1| ≤ (around m h p).2 := by
  have h0 : (0 : ℝ) ≤ h := (abs_nonneg _).trans ht
  obtain ⟨τ, hτ, e⟩ : ∃ τ : ℝ, |τ| ≤ 1 ∧ t = m + h * τ := by
    rcases h0.eq_or_lt with h1 | h1
    · refine ⟨0, by simp, ?_⟩
      rw [← h1] at ht ⊢
      have := abs_nonpos_iff.1 ht
      linarith
    · refine ⟨(t - m) / h, ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos h1, div_le_one h1]
      exact ht
  rw [e, ← evalP_recentre]
  unfold around
  cases recentre m h p with
  | nil => simp [evalP]
  | cons c l =>
    have h1 := abs_evalP_le hτ l
    have h2 : |τ * evalP l τ| ≤ sizeSum l := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ).trans h1
    simpa [evalP] using h2

/-- The value of each joint at a time of a piece; a joint without a polynomial stays at 0. -/
noncomputable def joint (ps : List (List ℚ)) (t : ℝ) (j : ℕ) : ℝ := evalP (ps.getD j []) t

lemma reads_part {t : Part} {s : ℝ} (hs : |s - t.m| ≤ t.h) (j : ℕ) :
    Reads (t.readings.getD j still) (joint t.joints s j) := by
  unfold Part.readings joint
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases t.joints[j]? with
  | none => exact reads_read (by simp [evalP])
  | some p => exact reads_read (around_spec hs p)

/-- The readings hold every value of the joints near their polynomials. -/
lemma reads_near {t : Part} {errors : List ℚ} {s : ℝ} (hs : |s - t.m| ≤ t.h) {q : ℕ → ℝ}
    (hq : ∀ j, |q j - joint t.joints s j| ≤ (errors.getD j 0 : ℚ))
    (hn : errors.length ≤ t.joints.length) (j : ℕ) :
    Reads ((t.readingsNear errors).getD j still) (q j) := by
  have h := hq j
  unfold joint at h
  unfold Part.readingsNear
  rw [List.getD_eq_getElem?_getD] at h
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx]
  cases e : t.joints[j]? with
  | none =>
    have hj : errors.length ≤ j := hn.trans (List.getElem?_eq_none_iff.1 e)
    refine reads_read ?_
    simpa [e, evalP, List.getElem?_eq_none hj] using h
  | some p =>
    have k := around_spec hs p
    rw [e, Option.getD_some] at h
    refine reads_read ?_
    have tri := abs_sub_le (q j) (evalP p s) ((around t.m t.h p).1 : ℝ)
    push_cast
    simp only [Nat.zero_add]
    linarith

/-- **Two bodies of a pair keep their clearance at every time of the part**, if the check passes,
for all values `q` of the joints that are as near to the path as `errors` says. -/
theorem clear_sound {bodies : List Body} {pairs : List Pair} {errors : List ℚ} {t : Part}
    (h : t.clear (bodies.map Body.prepare) pairs errors = true) {P : Pair} (hP : P ∈ pairs)
    {a b : Body}
    (ha : bodies[P.a]? = some a) (hb : bodies[P.b]? = some b) {c : ℚ}
    (hc : (a.radius + b.radius + c) * grid ≤ P.gap) {s : ℝ} (hs : |s - t.m| ≤ t.h)
    (hl : errors.length ≤ t.joints.length) {q : ℕ → ℝ}
    (hq : ∀ j, |q j - joint t.joints s j| ≤ (errors.getD j 0 : ℚ)) {X Y : E3}
    (hX : a.Holds q X) (hY : b.Holds q Y) :
    (c : ℝ) ≤ ‖X - Y‖ := by
  unfold Part.clear at h
  simp only [List.all_eq_true] at h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hP
  have h1 := h (P, i) (by rw [List.mem_zipIdx_iff_getElem?]; exact hi)
  obtain ⟨n, hn⟩ := exists_split h1
  have e : ∀ {k : ℕ} {d : Body}, bodies[k]? = some d →
      (((bodies.map Body.prepare).map fun b => b.place fun j => (t.readingsNear errors).getD j
        still).toArray).getD k [] =
        d.prepare.place fun j => (t.readingsNear errors).getD j still := by
    intro k d hd
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_map,
      hd]
    rfl
  simp only at hn
  rw [e ha, e hb] at hn
  exact dist_of_splits hn (covers_place (reads_near hs hq hl) a)
    (covers_place (reads_near hs hq hl) b) hc hX hY

/-- **Every joint is within its limits at every time of the part**, if the check passes. -/
theorem within_sound {limits : List (ℚ × ℚ)} {t : Part} (h : t.within limits = true) {j : ℕ}
    {p : List ℚ} {l : ℚ × ℚ} (hp : t.joints[j]? = some p) (hl : limits[j]? = some l) {s : ℝ}
    (hs : |s - t.m| ≤ t.h) : (l.1 : ℝ) ≤ evalP p s ∧ evalP p s ≤ l.2 := by
  unfold Part.within at h
  rw [List.all_eq_true] at h
  have h1 := h (p, l) (List.mem_iff_getElem?.2
    ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hp, hl⟩⟩)
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h1
  have h2 := abs_le.1 (around_spec hs p)
  have a1 : (l.1 : ℝ) ≤ (around t.m t.h p).1 - (around t.m t.h p).2 := by exact_mod_cast h1.1
  have a2 : ((around t.m t.h p).1 : ℝ) + (around t.m t.h p).2 ≤ l.2 := by exact_mod_cast h1.2
  constructor <;> linarith [h2.1, h2.2]

lemma parts_cover (ps : List (List ℚ)) : ∀ (fuel depth : ℕ) (m h : ℚ) (cuts : Cuts)
    {l : List Part} {rest : Cuts}, parts ps fuel depth m h cuts = some (l, rest) →
    (∀ t ∈ l, t.joints = ps) ∧ ∀ s : ℝ, |s - m| ≤ h → ∃ t ∈ l, |s - t.m| ≤ t.h
  | 0, _, _, _, _, _, _, e => by simp [parts] at e
  | _ + 1, _, _, _, [], _, _, e => by simp [parts] at e
  | fuel + 1, depth, m, h, (d, planes) :: cuts, l, rest, e => by
    rw [parts] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact ⟨by simp, fun s hs => ⟨_, List.mem_singleton_self _, hs⟩⟩
    · split at e
      · simp at e
      · rename_i l1 r1 e1
        split at e
        · simp at e
        · rename_i l2 r2 e2
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, -⟩ := e
          obtain ⟨j1, c1⟩ := parts_cover ps fuel _ _ _ _ e1
          obtain ⟨j2, c2⟩ := parts_cover ps fuel _ _ _ _ e2
          refine ⟨fun t ht => (List.mem_append.1 ht).elim (j1 t) (j2 t), fun s hs => ?_⟩
          rw [abs_le] at hs
          rcases le_total s m with hm | hm
          · obtain ⟨t, ht, h1⟩ := c1 s (by
              push_cast; rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
            exact ⟨t, List.mem_append_left _ ht, h1⟩
          · obtain ⟨t, ht, h1⟩ := c2 s (by
              push_cast; rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
            exact ⟨t, List.mem_append_right _ ht, h1⟩

/-- **The parts cover every time of the piece**, from 0 to 1. -/
theorem exists_part {ps : List (List ℚ)} {cuts : Cuts} {l : List Part}
    (h : pieceParts ps cuts = some l) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ t ∈ l, t.joints = ps ∧ |s - t.m| ≤ t.h := by
  unfold pieceParts at h
  split at h
  · rename_i l' e
    obtain rfl := Option.some.inj h
    obtain ⟨j, c⟩ := parts_cover ps _ _ _ _ _ e
    obtain ⟨t, ht, hs⟩ := c s (by push_cast; rw [abs_le]; constructor <;> linarith)
    exact ⟨t, ht, j t ht, hs⟩
  · simp at h

end Robot

end Englib
