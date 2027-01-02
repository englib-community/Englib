/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Speed.Defs
public import Englib.Control.Robotics.Motion
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# How fast the points of a robot move

The speed of a tool comes from all the joints at once: each joint adds its own speed times the
distance from its axis, and these add as vectors. How fast does a point move at the worst time of a
motion, and not only at the times that were looked at?

## Main definitions

* `Robot.velocity`: the velocity of a point, from the values and the speeds of the joints.
* `Robot.Part.slow`: the check.

## Main statements

* `Robot.hasDerivAt_place`: **`velocity` is the derivative of the position**.
* `Robot.slow_sound`: **if the check passes, the speed is within the limit at every time of the
  part**.

## Limits

Rigid links and a robot that follows the path. The speed is that of the path; the real one is
larger when the controller catches up.

## Tags

robot, speed, velocity, kinematics, trajectory

## Summary

- Contents: the velocity of a point carried by turning and sliding joints
- Results: a bound of its speed at every time of a polynomial motion

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

open Real

namespace Englib

namespace Robot

/-- The product of the unit vector of an axis with a vector: the velocity of a point that turns
about the axis with speed 1. -/
noncomputable def crossBy (a : Axis) (p : E3) : E3 :=
  match a with
  | .x => pt 0 (-p 2) (p 1)
  | .y => pt (p 2) 0 (-p 0)
  | .z => pt (-p 1) (p 0) 0

/-- One change of frame for the velocity `V` of the point `X`; the joints have the values `q` and
the speeds `w`. -/
noncomputable def Move.push (q w : ℕ → ℝ) (m : Move) (X V : E3) : E3 :=
  match m with
  | .shift _ => V
  | .turn a t => turnBy a t V
  | .hinge a j => turnBy a (q j) V + w j • crossBy a (turnBy a (q j) X)
  | .slide a j => slideBy a (w j) V

/-- **The velocity of a point** that the joints carry. -/
noncomputable def velocity (q w : ℕ → ℝ) (ms : List Move) (p : E3) : E3 :=
  match ms with
  | [] => 0
  | m :: ms => m.push q w (place q ms p) (velocity q w ms p)

/-! ### The velocity is the derivative -/

lemma hasDerivAt_coord {X : ℝ → E3} {V : E3} {t : ℝ} :
    HasDerivAt X V t ↔ ∀ i, HasDerivAt (fun s => X s i) (V i) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i => ?_
  rw [hasFDerivWithinAt_univ, hasDerivAt_iff_hasFDerivAt]
  exact iff_of_eq (congrArg₂ _ (by ext; simp) rfl)

lemma hasDerivAt_act {q : ℝ → ℕ → ℝ} {w : ℕ → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s => q s j) (w j) t) (m : Move) {X : ℝ → E3} {V : E3}
    (hX : HasDerivAt X V t) :
    HasDerivAt (fun s => m.act (q s) (X s)) (m.push (q t) w (X t) V) t := by
  rw [hasDerivAt_coord] at hX ⊢
  have h0 := hX 0
  have h1 := hX 1
  have h2 := hX 2
  cases m with
  | shift v =>
    intro i
    fin_cases i
    · exact h0.add_const (v.x : ℝ)
    · exact h1.add_const (v.y : ℝ)
    · exact h2.add_const (v.z : ℝ)
  | turn a θ =>
    have c := hasDerivAt_const t (cos (θ : ℝ))
    have s := hasDerivAt_const t (sin (θ : ℝ))
    cases a <;> intro i <;> fin_cases i <;>
      simp only [Move.act, Move.push, turnBy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pt_zero,
        pt_one, pt_two]
    · exact h0
    · exact ((c.mul h1).sub (s.mul h2)).congr_deriv (by ring)
    · exact ((s.mul h1).add (c.mul h2)).congr_deriv (by ring)
    · exact ((c.mul h0).add (s.mul h2)).congr_deriv (by ring)
    · exact h1
    · exact ((c.mul h2).sub (s.mul h0)).congr_deriv (by ring)
    · exact ((c.mul h0).sub (s.mul h1)).congr_deriv (by ring)
    · exact ((s.mul h0).add (c.mul h1)).congr_deriv (by ring)
    · exact h2
  | hinge a j =>
    have c := (hq j).cos
    have s := (hq j).sin
    cases a <;> intro i <;> fin_cases i <;>
      simp only [Move.act, Move.push, turnBy, crossBy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        pt_zero, pt_one, pt_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · exact h0.congr_deriv (by ring)
    · exact ((c.mul h1).sub (s.mul h2)).congr_deriv (by ring)
    · exact ((s.mul h1).add (c.mul h2)).congr_deriv (by ring)
    · exact ((c.mul h0).add (s.mul h2)).congr_deriv (by ring)
    · exact h1.congr_deriv (by ring)
    · exact ((c.mul h2).sub (s.mul h0)).congr_deriv (by ring)
    · exact ((c.mul h0).sub (s.mul h1)).congr_deriv (by ring)
    · exact ((s.mul h0).add (c.mul h1)).congr_deriv (by ring)
    · exact h2.congr_deriv (by ring)
  | slide a j =>
    have d := hq j
    cases a <;> intro i <;> fin_cases i <;>
      simp only [Move.act, Move.push, slideBy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pt_zero,
        pt_one, pt_two] <;>
      first
        | exact h0.add d | exact h1.add d | exact h2.add d | exact h0 | exact h1 | exact h2

/-- **`velocity` is the derivative of the position**, when `w` are the derivatives of the
joints. -/
theorem hasDerivAt_place {q : ℝ → ℕ → ℝ} {w : ℕ → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s => q s j) (w j) t) (p : E3) :
    ∀ ms : List Move, HasDerivAt (fun s => place (q s) ms p) (velocity (q t) w ms p) t
  | [] => hasDerivAt_const t p
  | m :: ms => hasDerivAt_act hq m (hasDerivAt_place hq p ms)

lemma evalP_addP (t : ℝ) : ∀ p q : List ℚ, evalP (addP p q) t = evalP p t + evalP q t
  | [], q => by simp [addP, evalP]
  | a :: p, [] => by simp [addP, evalP]
  | a :: p, b :: q => by
    have ih := evalP_addP t p q
    simp only [addP, evalP, List.foldr_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- **`diffP` is the derivative of a polynomial.** -/
theorem hasDerivAt_evalP (t : ℝ) : ∀ p : List ℚ, HasDerivAt (evalP p) (evalP (diffP p) t) t
  | [] => hasDerivAt_const t 0
  | c :: l => by
    have ih := hasDerivAt_evalP t l
    have h := ((hasDerivAt_id t).mul ih).const_add (c : ℝ)
    refine h.congr_deriv ?_
    rw [diffP, evalP_addP]
    simp [evalP]

/-! ### The velocity on the grid -/

/-- A speed is within a rate. -/
def Rates (r : Rate) (w : ℝ) : Prop := |w * 2 ^ trigBits - r.w| ≤ r.d

lemma rates_read {m h : ℚ} {w : ℝ} (hw : |w - m| ≤ h) : Rates (readRate m h) w := by
  have hT : (0 : ℝ) < 2 ^ trigBits := by positivity
  obtain ⟨m1, m2⟩ := floor_real (m * ((2 ^ trigBits : ℕ) : ℚ))
  have o1 := ceil_real (h * ((2 ^ trigBits : ℕ) : ℚ))
  simp only [Rates, readRate]
  generalize (m * ((2 ^ trigBits : ℕ) : ℚ)).floor = M at *
  generalize (h * ((2 ^ trigBits : ℕ) : ℚ)).ceil = O at *
  push_cast at m1 m2 o1 ⊢
  have : |(w - m) * 2 ^ trigBits| ≤ h * 2 ^ trigBits := by
    rw [abs_mul, abs_of_pos hT]; exact mul_le_mul_of_nonneg_right hw hT.le
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

lemma norm_crossBy_le (a : Axis) (p : E3) : ‖crossBy a p‖ ≤ ‖p‖ := by
  refine norm_le_of_sq (norm_nonneg _) ?_
  rw [norm_sq3]
  cases a <;> simp only [crossBy, pt_zero, pt_one, pt_two] <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

lemma crossBy_sub (a : Axis) (p q : E3) : crossBy a (p - q) = crossBy a p - crossBy a q := by
  cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [crossBy] <;> ring

lemma crossBy_smul (a : Axis) (c : ℝ) (p : E3) : crossBy a (c • p) = c • crossBy a p := by
  cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [crossBy]

/-- The coordinates across an axis. -/
def across (a : Axis) (p : V3 ℤ) : ℤ × ℤ :=
  match a with
  | .x => (p.y, p.z)
  | .y => (p.z, p.x)
  | .z => (p.x, p.y)

/-- The product of an axis with a point of the grid, times `w`, cut to the grid. -/
def spun (a : Axis) (w : ℤ) (p : V3 ℤ) : V3 ℤ :=
  match a with
  | .x => ⟨0, cut (-(w * p.z)), cut (w * p.y)⟩
  | .y => ⟨cut (w * p.z), 0, cut (-(w * p.x))⟩
  | .z => ⟨cut (-(w * p.y)), cut (w * p.x), 0⟩

lemma cut_div (a : ℤ) : 0 ≤ (a : ℝ) / 2 ^ trigBits - cut a ∧
    (a : ℝ) / 2 ^ trigBits - cut a ≤ 1 := by
  have hT : (0 : ℝ) < 2 ^ trigBits := by positivity
  obtain ⟨h1, h2⟩ := cut_real a
  constructor
  · rw [sub_nonneg, le_div_iff₀ hT]; exact h1
  · rw [sub_le_iff_le_add, div_le_iff₀ hT]; linarith

lemma spun_near (a : Axis) (w : ℤ) (p : V3 ℤ) :
    ‖((w : ℝ) / 2 ^ trigBits) • crossBy a p.onR - (spun a w p).onR‖ ≤ 2 := by
  have e1 : ∀ z : ℤ, (w : ℝ) / 2 ^ trigBits * (z : ℝ) = ((w * z : ℤ) : ℝ) / 2 ^ trigBits := by
    intro z; push_cast; ring
  have e2 : ∀ z : ℤ, (w : ℝ) / 2 ^ trigBits * -(z : ℝ) =
      ((-(w * z) : ℤ) : ℝ) / 2 ^ trigBits := by
    intro z; push_cast; ring
  refine norm_le_of_sq (by norm_num) ?_
  cases a <;>
    simp only [crossBy, spun, V3.onR, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero,
      pt_one, pt_two, e1, e2, mul_zero, Int.cast_zero, sub_zero]
  · obtain ⟨a1, a2⟩ := cut_div (-(w * p.z))
    obtain ⟨b1, b2⟩ := cut_div (w * p.y)
    nlinarith
  · obtain ⟨a1, a2⟩ := cut_div (w * p.z)
    obtain ⟨b1, b2⟩ := cut_div (-(w * p.x))
    nlinarith
  · obtain ⟨a1, a2⟩ := cut_div (-(w * p.y))
    obtain ⟨b1, b2⟩ := cut_div (w * p.x)
    nlinarith

lemma norm_cross_onR (a : Axis) (p : V3 ℤ) :
    ‖crossBy a p.onR‖ ≤ rootUp ((across a p).1 * (across a p).1 +
      (across a p).2 * (across a p).2) := by
  obtain ⟨R0, R1⟩ := rootUp_spec ((across a p).1 * (across a p).1 +
    (across a p).2 * (across a p).2)
  refine norm_le_of_sq R0.le (le_trans (le_of_eq ?_) R1)
  cases a <;> simp only [crossBy, across, V3.onR, pt_zero, pt_one, pt_two] <;> push_cast <;> ring

lemma spin_p (a : Axis) (r : Rate) (p v : Spot) :
    (v.spin a r p).p.onR = v.p.onR + (spun a r.w p.p).onR := by
  cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [V3.onR, spun, Spot.spin]

lemma spin_e (a : Axis) (r : Rate) (p v : Spot) : (v.spin a r p).e = v.e +
    (cut (((r.w.natAbs : ℤ) + r.d) * p.e + r.d * rootUp ((across a p.p).1 * (across a p.p).1 +
      (across a p.p).2 * (across a p.p).2)) + 3) := by
  cases a <;> rfl

/-- **What a hinge adds to a velocity, on the grid.** -/
lemma near_spin (a : Axis) {r : Rate} {ω : ℝ} (hr : Rates r ω) {p v : Spot} {X V : E3}
    (hp : Near p X) (hv : Near v V) : Near (v.spin a r p) (V + ω • crossBy a X) := by
  have hT : (0 : ℝ) < 2 ^ trigBits := by positivity
  have h1 := norm_cross_onR a p.p
  have h2 := spun_near a r.w p.p
  have h3 : ‖crossBy a ((grid : ℝ) • X - p.p.onR)‖ ≤ p.e := (norm_crossBy_le a _).trans hp
  unfold Near at hv ⊢
  rw [spin_p, spin_e]
  rw [crossBy_sub, crossBy_smul] at h3
  unfold Rates at hr
  generalize rootUp ((across a p.p).1 * (across a p.p).1 +
    (across a p.p).2 * (across a p.p).2) = R at h1 ⊢
  have hcost := (cut_div (((r.w.natAbs : ℤ) + r.d) * p.e + r.d * R)).2
  generalize cut (((r.w.natAbs : ℤ) + r.d) * p.e + r.d * R) = C at hcost ⊢
  generalize (spun a r.w p.p).onR = S at h2 ⊢
  generalize crossBy a p.p.onR = P at h1 h2 h3
  generalize crossBy a X = Y at h3 ⊢
  generalize v.p.onR = W at hv ⊢
  generalize (grid : ℝ) = G at h3 hv ⊢
  rw [Int.natCast_natAbs] at hcost
  push_cast at hcost ⊢
  generalize (2 : ℝ) ^ trigBits = T at hT hr h2 hcost
  have hd : |ω - r.w / T| ≤ r.d / T := by
    rw [le_div_iff₀ hT, ← abs_of_pos hT, ← abs_mul, abs_of_pos hT, sub_mul,
      div_mul_cancel₀ _ hT.ne']
    exact hr
  have hω : |ω| ≤ (|(r.w : ℝ)| + r.d) / T := by
    have := abs_sub_abs_le_abs_sub ω (r.w / T)
    rw [abs_div, abs_of_pos hT] at this
    rw [add_div]; linarith
  have k1 : ‖ω • (G • Y - P)‖ ≤ (|(r.w : ℝ)| + r.d) / T * p.e := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hω h3 (norm_nonneg _) ((abs_nonneg _).trans hω)
  have k2 : ‖(ω - r.w / T) • P‖ ≤ r.d / T * R := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hd h1 (norm_nonneg _) ((abs_nonneg _).trans hd)
  have key : G • (V + ω • Y) - (W + S) =
      (G • V - W) + (ω • (G • Y - P) + (ω - r.w / T) • P + ((r.w / T) • P - S)) := by
    rw [smul_add, smul_sub, sub_smul, smul_comm ω G]
    abel
  have e : (|(r.w : ℝ)| + r.d) / T * p.e + r.d / T * R =
      ((|(r.w : ℝ)| + r.d) * p.e + r.d * R) / T := by ring
  rw [key]
  refine (norm_add_le _ _).trans (add_le_add hv ?_)
  refine norm_add₃_le.trans ?_
  linarith

lemma along_rate {r : Rate} {w : ℝ} (hr : Rates r w) :
    |w * grid - r.along.mid| ≤ r.along.off := by
  have hT : (0 : ℝ) < 2 ^ trigBits := by positivity
  have hG : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  obtain ⟨a1, a2⟩ := cut_div (r.w * grid)
  obtain ⟨b1, b2⟩ := cut_div (r.d * grid)
  have h : |(w - r.w / 2 ^ trigBits) * grid| ≤ r.d * grid / 2 ^ trigBits := by
    rw [abs_mul, abs_of_pos hG, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hG.le
    rw [le_div_iff₀ hT, ← abs_of_pos hT, ← abs_mul, abs_of_pos hT, sub_mul,
      div_mul_cancel₀ _ hT.ne']
    exact hr
  have e : (w - r.w / 2 ^ trigBits) * grid = w * grid - r.w * grid / 2 ^ trigBits := by ring
  rw [e] at h
  simp only [Rate.along]
  push_cast at a1 a2 b1 b2 ⊢
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **One change of frame for a point and its velocity, on the grid.** -/
lemma near_push {q w : ℕ → ℝ} {r : ℕ → Reading} {u : ℕ → Rate} (hr : ∀ j, Reads (r j) (q j))
    (hu : ∀ j, Rates (u j) (w j)) (m : Move) {s : Spot × Spot} {X V : E3} (hX : Near s.1 X)
    (hV : Near s.2 V) : Near (m.prepare.applyRate r u s).1 (m.act q X) ∧
      Near (m.prepare.applyRate r u s).2 (m.push q w X V) := by
  have h := near_apply hr m hX
  refine ⟨h, ?_⟩
  cases m with
  | shift v => exact hV
  | turn a t => exact near_turn a hV (reads_read (by simp))
  | hinge a j => exact near_spin a (hu j) h (near_turn a hV (hr j))
  | slide a j => exact near_slide a hV (along_rate (hu j))

/-- **The velocity computed on the grid is as near to the true one as its error says.** -/
theorem near_velocity {q w : ℕ → ℝ} {r : ℕ → Reading} {u : ℕ → Rate}
    (hr : ∀ j, Reads (r j) (q j)) (hu : ∀ j, Rates (u j) (w j)) (v : V3 ℚ) :
    ∀ ms : List Move,
      let s := (ms.map Move.prepare).foldr (fun m s => m.applyRate r u s)
        (⟨onGrid v, 2⟩, ⟨⟨0, 0, 0⟩, 0⟩)
      Near s.1 (place q ms v.real) ∧ Near s.2 (velocity q w ms v.real)
  | [] => by
    refine ⟨by simpa [Near, place] using onGrid_near v, ?_⟩
    have e : V3.onR ⟨0, 0, 0⟩ = 0 := by refine ext3 ?_ ?_ ?_ <;> simp [V3.onR]
    simp [Near, velocity, e]
  | m :: ms => near_push hr hu m (near_velocity hr hu v ms).1 (near_velocity hr hu v ms).2

lemma norm_le_of_near {s : Spot} {V : E3} (h : Near s V) :
    (grid : ℝ) * ‖V‖ ≤ ((rootUp (dot s.p s.p) + s.e : ℤ) : ℝ) := by
  have hG : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  obtain ⟨N0, N1⟩ := rootUp_spec (dot s.p s.p)
  have h1 : ‖s.p.onR‖ ≤ rootUp (dot s.p s.p) := by
    refine norm_le_of_sq N0.le (le_trans (le_of_eq ?_) N1)
    simp only [dot, V3.onR, pt_zero, pt_one, pt_two]
    push_cast
    ring
  rw [← norm_smul_of_nonneg hG.le]
  have h2 := norm_add_le ((grid : ℝ) • V - s.p.onR) s.p.onR
  rw [sub_add_cancel] at h2
  have h3 : ‖(grid : ℝ) • V - s.p.onR‖ ≤ s.e := h
  push_cast
  linarith

/-! ### Over a part of the motion -/

/-- The speed of each joint at a time of a piece. -/
noncomputable def jointSpeed (ps : List (List ℚ)) (t : ℝ) (j : ℕ) : ℝ :=
  evalP (diffP (ps.getD j [])) t

lemma hasDerivAt_joint (ps : List (List ℚ)) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => joint ps s j) (jointSpeed ps t j) t :=
  hasDerivAt_evalP t _

lemma rates_part {t : Part} {s : ℝ} (hs : |s - t.m| ≤ t.h) (j : ℕ) :
    Rates (t.rates.getD j stillRate) (jointSpeed t.joints s j) := by
  unfold Part.rates jointSpeed
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases t.joints[j]? with
  | none => exact rates_read (by simp [evalP, diffP])
  | some p => exact rates_read (around_spec hs (diffP p))

/-- **If the check passes, the speed of every point is within its limit at every time of the
part**: the position has a derivative, and its size is at most the limit. -/
theorem slow_sound {points : List (Carried × ℚ)} {t : Part} (h : t.slow points = true)
    {ms : List Move} {v : V3 ℚ} {l : ℚ} (hp : (carry ms v, l) ∈ points) {s : ℝ}
    (hs : |s - t.m| ≤ t.h) :
    ∃ V : E3, HasDerivAt (fun x => place (joint t.joints x) ms v.real) V s ∧ ‖V‖ ≤ l := by
  refine ⟨_, hasDerivAt_place (hasDerivAt_joint t.joints s) v.real ms, ?_⟩
  have h1 := of_decide_eq_true (List.all_eq_true.1 h _ hp)
  have h2 := norm_le_of_near (near_velocity (reads_part hs) (rates_part hs) v ms).2
  have hG : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  have h3 : (((carry ms v).speed (fun j => t.readings.getD j still)
      (fun j => t.rates.getD j stillRate) : ℤ) : ℝ) ≤ l * (grid : ℝ) := by exact_mod_cast h1
  have h4 := h2.trans h3
  rw [mul_comm] at h4
  exact le_of_mul_le_mul_right h4 hG

/-- **If the check passes, the speed (or the acceleration) of every joint is within its limit at
every time of the part.** -/
theorem bounded_sound {twice : Bool} {limits : List ℚ} {t : Part}
    (h : t.bounded twice limits = true) {j : ℕ} {p : List ℚ} {l : ℚ}
    (hp : t.joints[j]? = some p) (hl : limits[j]? = some l) {s : ℝ} (hs : |s - t.m| ≤ t.h) :
    |evalP (if twice then diffP (diffP p) else diffP p) s| ≤ l := by
  unfold Part.bounded at h
  rw [List.all_eq_true] at h
  have h1 := of_decide_eq_true (h (p, l) (List.mem_iff_getElem?.2
    ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hp, hl⟩⟩))
  simp only at h1
  generalize (if twice then diffP (diffP p) else diffP p) = f at h1 ⊢
  have h2 := around_spec hs f
  rw [Rat.abs_eq_abs] at h1
  have h3 : |((around t.m t.h f).1 : ℝ)| + (around t.m t.h f).2 ≤ l := by exact_mod_cast h1
  have h4 := abs_sub_abs_le_abs_sub (evalP f s) (around t.m t.h f).1
  linarith

end Robot

end Englib
