/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Torque.Defs
public import Englib.Control.Robotics.Speed
public import Mathlib.Tactic.FieldSimp

/-!
# The torques that a motion needs

A robot is made of masses that its joints carry. To move them along a path against gravity, each
joint needs a torque (a slide needs a force). How large is it at the worst time of the path?

Each link is replaced by seven masses at points, with the same mass, centre and inertia
(`linkMasses`): for a rigid body, no more is needed to find the forces.

## Main definitions

* `Robot.acceleration`: the acceleration of a point that the joints carry.
* `Robot.lever`: how a point moves with one joint alone.
* `Robot.torque`: the sum over the masses of mass times (acceleration minus gravity) times lever
  (the principle of d'Alembert).

## Main statements

* `Robot.hasDerivAt_velocity`: **`acceleration` is the derivative of the velocity**.
* `Robot.power`: **the torques times the speeds of the joints give the change of the energy of the
  masses**: nothing is missing in `torque`.
* `Robot.strong_sound`: **if the check passes, every torque is within its limit at every time of the
  part**.
* `Robot.linkMasses_mass`, `Robot.linkMasses_moments`: the masses are those of the link.

## Limits

Rigid links, no friction, no inertia of the motors, and a robot that follows the path. Friction and
motors belong in the limits: lower them by what these take.

## Tags

robot, torque, inverse dynamics, d'Alembert, gravity, trajectory

## Summary

- Contents: the torque of each joint for a motion of a chain of links with mass
- Results: a bound at every time of a polynomial motion; the balance of energy

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

open Real

namespace Englib

namespace Robot

/-! ### Accelerations -/

/-- One change of frame for the acceleration `A` of the point `X` with the velocity `V`; the joints
have the values `q`, the speeds `w` and the accelerations `u`. -/
noncomputable def Move.push2 (q w u : ℕ → ℝ) (m : Move) (X V A : E3) : E3 :=
  match m with
  | .shift _ => A
  | .turn a t => turnBy a t A
  | .hinge a j => ((turnBy a (q j) A + w j • crossBy a (turnBy a (q j) V)) +
      u j • crossBy a (turnBy a (q j) X)) + w j • crossBy a (m.push q w X V)
  | .slide a j => slideBy a (u j) A

/-- **The acceleration of a point** that the joints carry. -/
noncomputable def acceleration (q w u : ℕ → ℝ) (ms : List Move) (p : E3) : E3 :=
  match ms with
  | [] => 0
  | m :: ms => m.push2 q w u (place q ms p) (velocity q w ms p) (acceleration q w u ms p)

lemma hasDerivAt_push {q w : ℝ → ℕ → ℝ} {u : ℕ → ℝ} {t : ℝ}
    (hq : ∀ j, HasDerivAt (fun s => q s j) (w t j) t)
    (hw : ∀ j, HasDerivAt (fun s => w s j) (u j) t) (m : Move) {X V : ℝ → E3} {A : E3}
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V A t) :
    HasDerivAt (fun s => m.push (q s) (w s) (X s) (V s)) (m.push2 (q t) (w t) u (X t) (V t) A)
      t := by
  rw [hasDerivAt_coord] at hX hV ⊢
  have x0 := hX 0
  have x1 := hX 1
  have x2 := hX 2
  have v0 := hV 0
  have v1 := hV 1
  have v2 := hV 2
  cases m with
  | shift v => exact hV
  | turn a θ =>
    have c := hasDerivAt_const t (cos (θ : ℝ))
    have s := hasDerivAt_const t (sin (θ : ℝ))
    cases a <;> intro i <;> fin_cases i <;>
      simp only [Move.push, Move.push2, turnBy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pt_zero,
        pt_one, pt_two]
    · exact v0
    · exact ((c.mul v1).sub (s.mul v2)).congr_deriv (by ring)
    · exact ((s.mul v1).add (c.mul v2)).congr_deriv (by ring)
    · exact ((c.mul v0).add (s.mul v2)).congr_deriv (by ring)
    · exact v1
    · exact ((c.mul v2).sub (s.mul v0)).congr_deriv (by ring)
    · exact ((c.mul v0).sub (s.mul v1)).congr_deriv (by ring)
    · exact ((s.mul v0).add (c.mul v1)).congr_deriv (by ring)
    · exact v2
  | hinge a j =>
    have c := (hq j).cos
    have s := (hq j).sin
    have d := hw j
    cases a <;> intro i <;> fin_cases i <;>
      simp only [Move.push, Move.push2, turnBy, crossBy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        pt_zero, pt_one, pt_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · refine (v0.add (d.mul (hasDerivAt_const t 0))).congr_deriv ?_
      ring
    · refine (((c.mul v1).sub (s.mul v2)).add
        (d.mul ((s.mul x1).add (c.mul x2)).neg)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply]; ring
    · refine (((s.mul v1).add (c.mul v2)).add
        (d.mul ((c.mul x1).sub (s.mul x2)))).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply]; ring
    · refine (((c.mul v0).add (s.mul v2)).add
        (d.mul ((c.mul x2).sub (s.mul x0)))).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply]; ring
    · refine (v1.add (d.mul (hasDerivAt_const t 0))).congr_deriv ?_
      ring
    · refine (((c.mul v2).sub (s.mul v0)).add
        (d.mul ((c.mul x0).add (s.mul x2)).neg)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply]; ring
    · refine (((c.mul v0).sub (s.mul v1)).add
        (d.mul ((s.mul x0).add (c.mul x1)).neg)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply]; ring
    · refine (((s.mul v0).add (c.mul v1)).add
        (d.mul ((c.mul x0).sub (s.mul x1)))).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply]; ring
    · refine (v2.add (d.mul (hasDerivAt_const t 0))).congr_deriv ?_
      ring
  | slide a j =>
    have d := hw j
    cases a <;> intro i <;> fin_cases i <;>
      simp only [Move.push, Move.push2, slideBy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pt_zero,
        pt_one, pt_two] <;>
      first
        | exact v0.add d | exact v1.add d | exact v2.add d | exact v0 | exact v1 | exact v2

/-- **`acceleration` is the derivative of the velocity.** -/
theorem hasDerivAt_velocity {q w : ℝ → ℕ → ℝ} {u : ℕ → ℝ} {t : ℝ}
    (hq : ∀ s j, HasDerivAt (fun s => q s j) (w s j) s)
    (hw : ∀ j, HasDerivAt (fun s => w s j) (u j) t) (p : E3) :
    ∀ ms : List Move, HasDerivAt (fun s => velocity (q s) (w s) ms p)
      (acceleration (q t) (w t) u ms p) t
  | [] => hasDerivAt_const t 0
  | m :: ms => hasDerivAt_push (hq t) hw m (hasDerivAt_place (hq t) p ms)
      (hasDerivAt_velocity hq hw p ms)

/-! ### Torques -/

/-- The scalar product of two vectors. -/
noncomputable def inn (a b : E3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- How a point moves with joint `j` alone, per unit of its speed. -/
noncomputable def lever (q : ℕ → ℝ) (j : ℕ) (ms : List Move) (p : E3) : E3 :=
  velocity q (fun i => if i = j then 1 else 0) ms p

/-- **The torque of joint `j`** (for a slide: its force): over the masses, mass times acceleration
minus gravity, times the lever of the joint. -/
noncomputable def torque (masses : List (ℚ × List Move × V3 ℚ)) (gravity : E3) (q w u : ℕ → ℝ)
    (j : ℕ) : ℝ :=
  (masses.map fun c => (c.1 : ℝ) * inn (acceleration q w u c.2.1 c.2.2.real - gravity)
    (lever q j c.2.1 c.2.2.real)).sum

lemma inn_add (a b c : E3) : inn a (b + c) = inn a b + inn a c := by simp [inn]; ring

lemma inn_smul (a b : E3) (r : ℝ) : inn a (r • b) = r * inn a b := by simp [inn]; ring

lemma inn_sum {ι : Type*} (s : Finset ι) (a : E3) (f : ι → E3) :
    inn a (∑ i ∈ s, f i) = ∑ i ∈ s, inn a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inn]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, inn_add, ih]

lemma push_add (q w w' : ℕ → ℝ) (r : ℝ) (m : Move) (X V V' : E3) :
    m.push q (fun i => w i + r * w' i) X (V + r • V') = m.push q w X V + r • m.push q w' X V' := by
  cases m with
  | shift v => rfl
  | turn a t => cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [Move.push, turnBy] <;> ring
  | hinge a j => cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [Move.push, turnBy, crossBy] <;> ring
  | slide a j => cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [Move.push, slideBy] <;> ring

lemma velocity_add (q w w' : ℕ → ℝ) (r : ℝ) (p : E3) : ∀ ms : List Move,
    velocity q (fun i => w i + r * w' i) ms p = velocity q w ms p + r • velocity q w' ms p
  | [] => by simp [velocity]
  | m :: ms => by rw [velocity, velocity_add q w w' r p ms, push_add]; rfl

lemma velocity_zero (q : ℕ → ℝ) (p : E3) (ms : List Move) :
    velocity q (fun _ => 0) ms p = 0 := by
  have h := velocity_add q (fun _ => 0) (fun _ => 0) 1 p ms
  simpa using h

/-- **The velocity is the sum of the levers times the speeds of the joints.** -/
theorem velocity_eq_sum {q w : ℕ → ℝ} {n : ℕ} (hw : ∀ j, n ≤ j → w j = 0) (p : E3)
    (ms : List Move) : velocity q w ms p = ∑ j ∈ Finset.range n, w j • lever q j ms p := by
  have key : ∀ k, velocity q (fun i => if i < k then w i else 0) ms p =
      ∑ j ∈ Finset.range k, w j • lever q j ms p := by
    intro k
    induction k with
    | zero => simpa using velocity_zero q p ms
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, lever, ← velocity_add]
      congr 1
      funext i
      rcases lt_trichotomy i k with h | h | h
      · simp [h, h.ne, h.trans (Nat.lt_succ_self k)]
      · simp [h]
      · simp [h.ne', not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h)]
  rw [← key n]
  congr 1
  funext i
  by_cases h : i < n
  · simp [h]
  · simp [h, hw i (not_lt.1 h)]

/-- The energy of the masses: half of mass times the square of the speed, minus mass times gravity
times place. -/
noncomputable def energy (masses : List (ℚ × List Move × V3 ℚ)) (gravity : E3) (q w : ℕ → ℝ) : ℝ :=
  (masses.map fun c => (c.1 : ℝ) * (inn (velocity q w c.2.1 c.2.2.real)
    (velocity q w c.2.1 c.2.2.real) / 2 - inn gravity (place q c.2.1 c.2.2.real))).sum

lemma HasDerivAt.inn {X Y : ℝ → E3} {V W : E3} {t : ℝ} (hX : HasDerivAt X V t)
    (hY : HasDerivAt Y W t) :
    HasDerivAt (fun s => Robot.inn (X s) (Y s)) (Robot.inn V (Y t) + Robot.inn (X t) W) t := by
  rw [hasDerivAt_coord] at hX hY
  refine ((((hX 0).mul (hY 0)).add ((hX 1).mul (hY 1))).add ((hX 2).mul (hY 2))).congr_deriv ?_
  simp only [Robot.inn]; ring

/-- **The torques times the speeds of the joints are the change of the energy of the masses**, so
the torques are those that the motion needs: no force is missing. -/
theorem power {q w : ℝ → ℕ → ℝ} {u : ℕ → ℝ} {t : ℝ} {n : ℕ}
    (hq : ∀ s j, HasDerivAt (fun s => q s j) (w s j) s)
    (hw : ∀ j, HasDerivAt (fun s => w s j) (u j) t) (hn : ∀ j, n ≤ j → w t j = 0)
    (gravity : E3) : ∀ masses : List (ℚ × List Move × V3 ℚ),
      HasDerivAt (fun s => energy masses gravity (q s) (w s))
        (∑ j ∈ Finset.range n, w t j * torque masses gravity (q t) (w t) u j) t
  | [] => by simpa [energy, torque] using hasDerivAt_const t (0 : ℝ)
  | c :: l => by
    have hV := hasDerivAt_velocity hq hw c.2.2.real c.2.1
    have hX := hasDerivAt_place (hq t) c.2.2.real c.2.1
    have h := ((((HasDerivAt.inn hV hV).div_const 2).sub
      (HasDerivAt.inn (hasDerivAt_const t gravity) hX)).const_mul (c.1 : ℝ)).add
      (power hq hw hn gravity l)
    simp only [energy, List.map_cons, List.sum_cons]
    refine h.congr_deriv ?_
    have e : ∑ j ∈ Finset.range n, w t j * torque (c :: l) gravity (q t) (w t) u j =
        c.1 * inn (acceleration (q t) (w t) u c.2.1 c.2.2.real - gravity)
          (velocity (q t) (w t) c.2.1 c.2.2.real) +
        ∑ j ∈ Finset.range n, w t j * torque l gravity (q t) (w t) u j := by
      rw [velocity_eq_sum hn, inn_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inn_smul]
      simp only [torque, List.map_cons, List.sum_cons]
      ring
    rw [e]
    simp only [inn, PiLp.sub_apply, PiLp.zero_apply]
    ring

/-! ### On the grid -/

/-- **One change of frame for a point, its velocity and its acceleration, on the grid.** -/
lemma near_push2 {q w u : ℕ → ℝ} {r : ℕ → Reading} {ρ σ : ℕ → Rate} (hr : ∀ j, Reads (r j) (q j))
    (hρ : ∀ j, Rates (ρ j) (w j)) (hσ : ∀ j, Rates (σ j) (u j)) (m : Move)
    {s : (Spot × Spot) × Spot} {X V A : E3} (hX : Near s.1.1 X) (hV : Near s.1.2 V)
    (hA : Near s.2 A) : Near (m.prepare.applyRate2 r ρ σ s).2 (m.push2 q w u X V A) := by
  have h := near_push hr hρ m hX hV
  cases m with
  | shift v => exact hA
  | turn a t => exact near_turn a hA (reads_read (by simp))
  | hinge a j => exact near_spin a (hρ j) h.2 (near_spin a (hσ j) h.1
      (near_spin a (hρ j) (near_turn a hV (hr j)) (near_turn a hA (hr j))))
  | slide a j => exact near_slide a hA (along_rate (hσ j))

lemma near_rest : Near rest 0 := by
  have e : V3.onR ⟨0, 0, 0⟩ = 0 := by refine ext3 ?_ ?_ ?_ <;> simp [V3.onR]
  simp [Near, rest, e]

/-- **The acceleration computed on the grid is as near to the true one as its error says.** -/
theorem near_acceleration {q w u : ℕ → ℝ} {r : ℕ → Reading} {ρ σ : ℕ → Rate}
    (hr : ∀ j, Reads (r j) (q j)) (hρ : ∀ j, Rates (ρ j) (w j)) (hσ : ∀ j, Rates (σ j) (u j))
    (v : V3 ℚ) : ∀ ms : List Move,
      let s := (ms.map Move.prepare).foldr (fun m s => m.applyRate2 r ρ σ s)
        ((⟨onGrid v, 2⟩, rest), rest)
      (Near s.1.1 (place q ms v.real) ∧ Near s.1.2 (velocity q w ms v.real)) ∧
        Near s.2 (acceleration q w u ms v.real)
  | [] => ⟨⟨by simpa [Near, place] using onGrid_near v, near_rest⟩, near_rest⟩
  | m :: ms => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := near_acceleration hr hρ hσ v ms
    exact ⟨near_push hr hρ m h1 h2, near_push2 hr hρ hσ m h1 h2 h3⟩

lemma near_pull {q w u : ℕ → ℝ} {r : ℕ → Reading} {ρ σ : ℕ → Rate}
    (hr : ∀ j, Reads (r j) (q j)) (hρ : ∀ j, Rates (ρ j) (w j)) (hσ : ∀ j, Rates (σ j) (u j))
    (v g : V3 ℚ) (ms : List Move) : Near ((carry ms v).pull r ρ σ (onGrid g))
      (acceleration q w u ms v.real - g.real) := by
  have h := (near_acceleration hr hρ hσ v ms).2
  have hg := onGrid_near g
  unfold Near at h
  simp only [Carried.pull, carry, Near]
  generalize ((ms.map Move.prepare).foldr (fun m s => m.applyRate2 r ρ σ s)
    ((⟨onGrid v, 2⟩, rest), rest)).2 = s at h ⊢
  have e : (grid : ℝ) • (acceleration q w u ms v.real - g.real) -
      V3.onR ⟨s.p.x - (onGrid g).x, s.p.y - (onGrid g).y, s.p.z - (onGrid g).z⟩ =
      ((grid : ℝ) • acceleration q w u ms v.real - s.p.onR) -
        ((grid : ℝ) • g.real - (onGrid g).onR) := by
    refine ext3 ?_ ?_ ?_ <;> simp [V3.onR] <;> ring
  rw [e]
  push_cast
  exact (norm_sub_le _ _).trans (add_le_add h hg)

lemma near_lever {q : ℕ → ℝ} {r : ℕ → Reading} (hr : ∀ j, Reads (r j) (q j)) (j : ℕ) (v : V3 ℚ)
    (ms : List Move) : Near ((carry ms v).lever r j) (lever q j ms v.real) := by
  refine (near_velocity hr (u := only j) (w := fun i => if i = j then 1 else 0) (fun i => ?_)
    v ms).2
  by_cases h : i = j <;> simp [only, Rates, h]

lemma abs_inn_le (a b : E3) : |inn a b| ≤ ‖a‖ * ‖b‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq3, norm_sq3]
  simp only [inn]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 1 * b 2 - a 2 * b 1)]

lemma norm_onR_le (p : V3 ℤ) : ‖p.onR‖ ≤ rootUp (dot p p) := by
  obtain ⟨N0, N1⟩ := rootUp_spec (dot p p)
  refine norm_le_of_sq N0.le (le_trans (le_of_eq ?_) N1)
  simp only [dot, V3.onR, pt_zero, pt_one, pt_two]
  push_cast
  ring

/-- **A scalar product on the grid.** -/
lemma near_inn {a b : Spot} {A B : E3} (ha : Near a A) (hb : Near b B) :
    |(grid : ℝ) * grid * inn A B - dot a.p b.p| ≤ dotCost a b := by
  unfold Near at ha hb
  have na := norm_onR_le a.p
  have nb := norm_onR_le b.p
  have e : (grid : ℝ) * grid * inn A B - dot a.p b.p =
      inn a.p.onR ((grid : ℝ) • B - b.p.onR) + inn ((grid : ℝ) • A - a.p.onR) b.p.onR +
        inn ((grid : ℝ) • A - a.p.onR) ((grid : ℝ) • B - b.p.onR) := by
    simp only [inn, dot, V3.onR, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one,
      pt_two]
    push_cast
    ring
  have a0 : (0 : ℝ) ≤ a.e := (norm_nonneg _).trans ha
  have h1 := (abs_inn_le a.p.onR ((grid : ℝ) • B - b.p.onR)).trans
    (mul_le_mul na hb (norm_nonneg _) ((norm_nonneg _).trans na))
  have h2 := (abs_inn_le ((grid : ℝ) • A - a.p.onR) b.p.onR).trans
    (mul_le_mul ha nb (norm_nonneg _) a0)
  have h3 := (abs_inn_le ((grid : ℝ) • A - a.p.onR) ((grid : ℝ) • B - b.p.onR)).trans
    (mul_le_mul ha hb (norm_nonneg _) a0)
  rw [e]
  simp only [dotCost]
  push_cast
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- A joint that is not on the way to a point does not move it. -/
lemma lever_eq_zero (q : ℕ → ℝ) (j : ℕ) (p : E3) : ∀ {ms : List Move},
    (ms.map Move.prepare).any (Step.uses j) = false → lever q j ms p = 0
  | [], _ => rfl
  | m :: ms, h => by
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff] at h
    have ih : velocity q (fun i => if i = j then 1 else 0) ms p = 0 := lever_eq_zero q j p h.2
    rw [lever, velocity, ih]
    have h1 := h.1
    cases m with
    | shift v => rfl
    | turn a t => cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [Move.push, turnBy]
    | hinge a i =>
      have hi : i ≠ j := by simpa [Move.prepare, Step.uses] using h1
      cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [Move.push, turnBy, hi]
    | slide a i =>
      have hi : i ≠ j := by simpa [Move.prepare, Step.uses] using h1
      cases a <;> refine ext3 ?_ ?_ ?_ <;> simp [Move.push, slideBy, hi]

lemma torqueBound_sound {q w u : ℕ → ℝ} {r : ℕ → Reading} {ρ σ : ℕ → Rate}
    (hr : ∀ j, Reads (r j) (q j)) (hρ : ∀ j, Rates (ρ j) (w j)) (hσ : ∀ j, Rates (σ j) (u j))
    (g : V3 ℚ) (j : ℕ) (masses : List (ℚ × List Move × V3 ℚ)) :
    (grid : ℝ) * grid * |torque masses g.real q w u j| ≤
      (torqueBound r ((masses.map fun c => (c.1, carry c.2.1 c.2.2)).map fun c =>
        (c.1, c.2, c.2.pull r ρ σ (onGrid g))) j : ℝ) := by
  have key : ∀ l : List (ℚ × List Move × V3 ℚ),
      let s := ((l.map fun c => (c.1, carry c.2.1 c.2.2)).map fun c =>
        (c.1, c.2, c.2.pull r ρ σ (onGrid g))).foldr (fun e s =>
          if !e.2.1.steps.any (Step.uses j) then s else
          let l := e.2.1.lever r j
          (s.1 + e.1 * (dot e.2.2.p l.p : ℚ), s.2 + e.1.abs * (dotCost e.2.2 l : ℚ)))
          ((0, 0) : ℚ × ℚ)
      |(grid : ℝ) * grid * torque l g.real q w u j - s.1| ≤ s.2 := by
    intro l
    induction l with
    | nil => simp [torque]
    | cons c l ih =>
      have h := near_inn (near_pull hr hρ hσ c.2.2 g c.2.1) (near_lever hr j c.2.2 c.2.1)
      have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (c.1 : ℝ))
      rw [← abs_mul] at h'
      simp only [List.map_cons, List.foldr_cons, torque, List.sum_cons] at ih ⊢
      generalize List.foldr _ _ _ = s at ih ⊢
      by_cases hu : (carry c.2.1 c.2.2).steps.any (Step.uses j) = false
      · rw [lever_eq_zero q j _ (by simpa [carry] using hu)]
        simpa [hu, inn] using ih
      simp only [Bool.not_eq_false] at hu
      simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Rat.abs_eq_abs]
      push_cast
      refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add ih h'))
      ring
  have h := key masses
  have hG : (0 : ℝ) ≤ (grid : ℝ) * grid := by positivity
  unfold torqueBound
  simp only at h ⊢
  generalize List.foldr _ _ _ = s at h ⊢
  rw [Rat.abs_eq_abs]
  push_cast
  have h2 := abs_sub_abs_le_abs_sub ((grid : ℝ) * grid * torque masses g.real q w u j) s.1
  rw [abs_mul, abs_of_nonneg hG] at h2
  linarith

/-- The acceleration of each joint at a time of a piece. -/
noncomputable def jointAcceleration (ps : List (List ℚ)) (t : ℝ) (j : ℕ) : ℝ :=
  evalP (diffP (diffP (ps.getD j []))) t

lemma hasDerivAt_jointSpeed (ps : List (List ℚ)) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => jointSpeed ps s j) (jointAcceleration ps t j) t :=
  hasDerivAt_evalP t _

lemma near_div {x : ℝ} {m h T : ℚ} (hT : 0 < T) (hx : |x - m| ≤ h) :
    |x / T - (m / T : ℚ)| ≤ (h / T : ℚ) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast hT
  push_cast
  rw [← sub_div, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right hx hT.le

lemma ratesIn_part {t : Part} {T : ℚ} (hT : 0 < T) {s : ℝ} (hs : |s - t.m| ≤ t.h) (j : ℕ) :
    Rates ((t.ratesIn T).getD j stillRate) (jointSpeed t.joints s j / T) := by
  unfold Part.ratesIn jointSpeed
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases t.joints[j]? with
  | none => exact rates_read (by simp [evalP, diffP])
  | some p => exact rates_read (near_div hT (around_spec hs (diffP p)))

lemma rates2_part {t : Part} {T : ℚ} (hT : 0 < T) {s : ℝ} (hs : |s - t.m| ≤ t.h) (j : ℕ) :
    Rates ((t.rates2 T).getD j stillRate) (jointAcceleration t.joints s j / T ^ 2) := by
  unfold Part.rates2 jointAcceleration
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases t.joints[j]? with
  | none => exact rates_read (by simp [evalP, diffP])
  | some p =>
    have h := near_div (mul_pos hT hT) (around_spec hs (diffP (diffP p)))
    rw [Rat.cast_mul, ← sq] at h
    exact rates_read h

/-- **If the check passes, the torque of every joint is within its limit at every time of the
part**, in a piece that takes the time `T`. -/
theorem strong_sound {masses : List (ℚ × List Move × V3 ℚ)} {g : V3 ℚ} {limits : List ℚ} {T : ℚ}
    (hT : 0 < T) {t : Part}
    (h : t.strong (masses.map fun c => (c.1, carry c.2.1 c.2.2)) g limits T = true) {j : ℕ} {l : ℚ}
    (hl : limits[j]? = some l) {s : ℝ} (hs : |s - t.m| ≤ t.h) :
    |torque masses g.real (joint t.joints s) (fun j => jointSpeed t.joints s j / T)
      (fun j => jointAcceleration t.joints s j / (T : ℝ) ^ 2) j| ≤ l := by
  have h1 := of_decide_eq_true (List.all_eq_true.1 h (l, j)
    (by rw [List.mem_zipIdx_iff_getElem?]; exact hl))
  have h2 := torqueBound_sound (reads_part hs) (ratesIn_part hT hs) (rates2_part hT hs) g j masses
  have hG : (0 : ℝ) < (grid : ℝ) * grid := by norm_num [grid]
  have h3 := h2.trans (by exact_mod_cast h1 : _ ≤ (l : ℝ) * ((grid : ℝ) * grid))
  rw [mul_comm] at h3
  exact le_of_mul_le_mul_right h3 hG

/-! ### The masses of a link -/

lemma nearRoot_pos (q : ℚ) : 0 < nearRoot q := by
  unfold nearRoot
  have : 0 < rootUp (q * ((4 ^ trigBits : ℕ) : ℚ)).floor := by unfold rootUp; positivity
  positivity

/-- A weighted sum over masses at points. -/
def weigh (l : List (ℚ × V3 ℚ)) (f : V3 ℚ → ℚ) : ℚ := (l.map fun e => e.1 * f e.2).sum

/-- **The masses have the mass and the centre of the link.** -/
theorem linkMasses_mass (m : ℚ) (c : V3 ℚ) (I : Sym3) :
    weigh (linkMasses m c I) (fun _ => 1) = m ∧ weigh (linkMasses m c I) (fun p => p.x - c.x) = 0 ∧
      weigh (linkMasses m c I) (fun p => p.y - c.y) = 0 ∧
      weigh (linkMasses m c I) (fun p => p.z - c.z) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [weigh, linkMasses, Sym3.squares, pairMass]

/-- **The masses have the second moments of the link**, and so its inertia, when a body can have it
(`Sym3.psd`). -/
theorem linkMasses_moments (m : ℚ) (c : V3 ℚ) {I : Sym3} (h : I.spread.psd = true) :
    let W := fun f => weigh (linkMasses m c I) f
    W (fun p => (p.x - c.x) * (p.x - c.x)) = I.spread.xx ∧
    W (fun p => (p.x - c.x) * (p.y - c.y)) = I.spread.xy ∧
    W (fun p => (p.x - c.x) * (p.z - c.z)) = I.spread.xz ∧
    W (fun p => (p.y - c.y) * (p.y - c.y)) = I.spread.yy ∧
    W (fun p => (p.y - c.y) * (p.z - c.z)) = I.spread.yz ∧
    W (fun p => (p.z - c.z) * (p.z - c.z)) = I.spread.zz := by
  have pair : ∀ (d : ℚ) (v : V3 ℚ) (f : V3 ℚ → ℚ) (a b : ℚ),
      (∀ s : ℚ, f ⟨c.x + s * v.x, c.y + s * v.y, c.z + s * v.z⟩ = (s * a) * (s * b)) →
      weigh (pairMass m c d v) f = d * a * b := by
    intro d v f a b hf
    have hs := (nearRoot_pos (3 * d / m)).ne'
    have hm := hf (-nearRoot (3 * d / m))
    simp only [neg_mul, ← sub_eq_add_neg] at hm
    simp only [weigh, pairMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf, hm]
    generalize nearRoot (3 * d / m) = s at hs
    field_simp
    ring
  have add : ∀ (l l' : List (ℚ × V3 ℚ)) f, weigh (l ++ l') f = weigh l f + weigh l' f := by
    intro l l' f; simp [weigh]
  have key : ∀ (f : V3 ℚ → ℚ) (a : V3 ℚ → ℚ) (b : V3 ℚ → ℚ), f c = 0 →
      (∀ (v : V3 ℚ) (s : ℚ), f ⟨c.x + s * v.x, c.y + s * v.y, c.z + s * v.z⟩ =
        (s * a v) * (s * b v)) →
      weigh (linkMasses m c I) f = (I.spread.squares.map fun e => e.1 * a e.2 * b e.2).sum := by
    intro f a b h0 hf
    have h1 : weigh (linkMasses m c I) f =
        weigh (I.spread.squares.flatMap fun e => pairMass m c e.1 e.2) f := by
      simp [weigh, linkMasses, h0]
    rw [h1]
    generalize I.spread.squares = l
    induction l with
    | nil => simp [weigh]
    | cons e l ih => rw [List.flatMap_cons, add, ih, pair _ _ f _ _ (hf e.2)]; simp
  intro W
  have e1 := key (fun p => (p.x - c.x) * (p.x - c.x)) (·.x) (·.x) (by simp) (by intros; ring)
  have e2 := key (fun p => (p.x - c.x) * (p.y - c.y)) (·.x) (·.y) (by simp) (by intros; ring)
  have e3 := key (fun p => (p.x - c.x) * (p.z - c.z)) (·.x) (·.z) (by simp) (by intros; ring)
  have e4 := key (fun p => (p.y - c.y) * (p.y - c.y)) (·.y) (·.y) (by simp) (by intros; ring)
  have e5 := key (fun p => (p.y - c.y) * (p.z - c.z)) (·.y) (·.z) (by simp) (by intros; ring)
  have e6 := key (fun p => (p.z - c.z) * (p.z - c.z)) (·.z) (·.z) (by simp) (by intros; ring)
  change W _ = _ at e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, e5, e6]
  generalize I.spread = S at h
  obtain ⟨xx, xy, xz, yy, yz, zz⟩ := S
  simp only [Sym3.psd, psd2] at h
  simp only [Sym3.squares, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases hx : xx = 0
  · subst hx
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨rfl, rfl⟩, ⟨_, _⟩, h3⟩ := h
    by_cases hy : yy = 0
    · subst hy
      obtain rfl : yz = 0 := by nlinarith
      simp
    · simp only [mul_zero, sub_zero, hy, ite_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · simp only [hx, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨_, ⟨_, _⟩, h3⟩ := h
    have a1 : yy - xy / xx * xy = yy - xy * xy / xx := by ring
    have a2 : yz - xy / xx * xz = yz - xy * xz / xx := by ring
    rw [a1, a2]
    by_cases hy : yy - xy * xy / xx = 0
    · rw [hy] at h3 ⊢
      have hz : yz - xy * xz / xx = 0 := by nlinarith
      rw [hz]
      have b1 : yy = xy * xy / xx := by linarith
      have b2 : yz = xy * xz / xx := by linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [b1, b2, mul_one, mul_zero, zero_add, add_zero, sub_zero, ite_true] <;> field_simp
      ring
    · obtain ⟨Y, hY⟩ : ∃ Y, yy = Y + xy * xy / xx := ⟨yy - xy * xy / xx, by ring⟩
      obtain ⟨Z, hZ⟩ : ∃ Z, yz = Z + xy * xz / xx := ⟨yz - xy * xz / xx, by ring⟩
      subst hY hZ
      simp only [add_sub_cancel_right] at hy ⊢
      simp only [hy, ite_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end Robot

end Englib
