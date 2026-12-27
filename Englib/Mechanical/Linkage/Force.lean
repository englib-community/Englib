/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig
public import Englib.Core.Poly.Track
public import Englib.Mechanical.Linkage.Force.Defs
public import Englib.Mechanical.Linkage.Speed
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Forces in a planar linkage at a constant speed of the crank

The bodies of a mechanism (crank, rods, pistons) have masses, and loads act on them. While the crank
turns at a constant speed, the pins must give each body the acceleration that the motion asks for.
The equations of Newton and Euler for each body,

`m a = Σ forces`, `I α = Σ moments about the centre of mass`,

are linear in the unknown reactions: the forces in the pins, the push of a guide, the torque of the
motor. This module follows the motion proved in `Linkage`, its velocities and accelerations
(`Linkage.Speed`), and these equations, by polynomials with an error (`Core.Poly.Track`), over a
whole piece of the turn at once. So the matrix of the reactions has an inverse at every angle (there
is exactly one set of reactions), and their sizes are bounded at every angle, not at sampled ones.

The accelerations grow as the square of the speed `ω`, and the reactions are linear in `ω²`. So two
speeds are enough for a whole range: between them the reactions are a mean of those at the ends.

## Main definitions

* `Linkage.Situation`: the crank's direction, the joints, their velocities and accelerations.
* `Linkage.Machine.Balance`: **the equations of Newton and Euler** for every body.
* `Linkage.ForceLimit.Holds`: a limit on reactions, velocities or accelerations.

## Main statements

* `Linkage.stateOf_spec`: velocities, accelerations and the angle in degrees are followed.
* `Linkage.balance_iff`: the equations of Newton and Euler are linear equations in the reactions.
* `Linkage.ForceCovered.spec`: **at every angle of a piece and every speed of the range there is
  exactly one set of reactions, and it keeps every limit**.

## Implementation notes

Rigid bodies in one plane, a constant speed of the crank, pins without friction and play. The torque
is the one that keeps the speed constant.

## Tags

kinetostatics, dynamics, linkage, pin force, torque, Newton-Euler, slider-crank

## Summary

- Contents: masses, loads and reactions of a planar mechanism at a constant speed of its crank
- Results: **pin forces and motor torque exist, are unique and stay within limits at every angle**
  and for every speed of a range

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

open Set Matrix Real

namespace Englib

namespace Linkage

variable {n B : ℕ}

/-- The crank at `θ`, the joints, their velocities and their accelerations (per radian of the
crank). -/
structure Situation (n : ℕ) where
  /-- Angle of the crank. -/
  θ : ℝ
  /-- Joints. -/
  x : Fin n → ℝ
  /-- Velocities. -/
  v : Fin n → ℝ
  /-- Accelerations. -/
  a : Fin n → ℝ

namespace Situation

variable (r : Situation n)

/-- A coordinate. -/
noncomputable def pos (f : Form n) : ℝ := f.eval (cos r.θ) (sin r.θ) r.x

/-- Its velocity per radian of the crank. -/
noncomputable def vel (f : Form n) : ℝ := f.lin (-sin r.θ) (cos r.θ) r.v

/-- Its acceleration per radian squared of the crank. -/
noncomputable def acc (f : Form n) : ℝ := f.lin (-cos r.θ) (-sin r.θ) r.a

end Situation

/-- The part of a wrench on a body: its force along the two axes and its moment about the centre of
mass of the body. -/
noncomputable def Wrench.partR (w : Wrench n) (r : Situation n) (b : Body n) (axis : ℕ) : ℝ :=
  match axis with
  | 0 => w.dx
  | 1 => w.dy
  | _ => (w.dy * (r.pos w.x - r.pos b.gx) - w.dx * (r.pos w.y - r.pos b.gy)) + w.q

/-- The part of a reaction of value 1 on the body number `i`: the wrench itself on the body on which
it acts, its opposite on the body that receives it, nothing on the others. -/
noncomputable def Reaction.onBody (q : Reaction n) (r : Situation n) (b : Body n) (i axis : ℕ) : ℝ
:= if q.on = i then q.w.partR r b axis
  else if q.by_ = some i then -q.w.partR r b axis
  else 0

/-- The part of the loads on the body number `i`, with the angle of the crank at `φ` degrees. -/
noncomputable def loadOn (ls : List (Load n)) (φ : ℝ) (r : Situation n) (b : Body n)
    (i axis : ℕ) : ℝ :=
  (ls.map fun l => if l.on = i then (l.k₀ + l.k₁ * φ) * l.w.partR r b axis else 0).sum

/-- The angular acceleration of a body per radian squared of the crank: for a body with a vector `d`
of constant length `L`, `(d × d″) / L²`. -/
noncomputable def Turn.accR (r : Situation n) : Turn n → ℝ
  | .none => 0
  | .crank => 0
  | .rod dx dy L => (r.pos dx * r.acc dy - r.pos dy * r.acc dx) / (L * L)

/-- **The equations of Newton and Euler.** For the speed `ω` of the crank, the loads `ls` at the
angle of `φ` degrees and the values `u` of the reactions, each body has: mass times acceleration of
its centre of mass = reactions + loads + weight; moment of inertia times angular acceleration =
moments of the reactions and of the loads about the centre of mass. -/
def Machine.Balance (M : Machine n B) (r : Situation n) (ls : List (Load n)) (φ ω : ℝ)
    (u : Fin (3 * B) → ℝ) : Prop :=
  ∀ i : Fin B,
    (M.bodies i).m * (ω ^ 2 * r.acc (M.bodies i).gx) =
      ∑ j, u j * (M.reactions j).onBody r (M.bodies i) i 0 + loadOn ls φ r (M.bodies i) i 0 +
        (M.bodies i).m * M.gx ∧
    (M.bodies i).m * (ω ^ 2 * r.acc (M.bodies i).gy) =
      ∑ j, u j * (M.reactions j).onBody r (M.bodies i) i 1 + loadOn ls φ r (M.bodies i) i 1 +
        (M.bodies i).m * M.gy ∧
    (M.bodies i).I * (ω ^ 2 * (M.bodies i).turn.accR r) =
      ∑ j, u j * (M.reactions j).onBody r (M.bodies i) i 2 + loadOn ls φ r (M.bodies i) i 2

/-- A limit holds, for the speed `ω` of the crank and the reactions `u`. -/
def ForceLimit.Holds {m : ℕ} (r : Situation n) (ω : ℝ) (u : Fin m → ℝ) : ForceLimit n m → Prop
  | .size cx cy hi => sqrt ((∑ j, cx j * u j) ^ 2 + (∑ j, cy j * u j) ^ 2) ≤ hi
  | .value c lo hi => (∀ a ∈ lo, (a : ℝ) ≤ ∑ j, c j * u j) ∧ ∀ b ∈ hi, ∑ j, c j * u j ≤ (b : ℝ)
  | .speed x y hi => ω * sqrt (r.vel x ^ 2 + r.vel y ^ 2) ≤ hi
  | .accel x y hi => ω ^ 2 * sqrt (r.acc x ^ 2 + r.acc y ^ 2) ≤ hi
  | .spin dx dy L hi => ω * |(r.pos dx * r.vel dy - r.pos dy * r.vel dx) / (L * L)| ≤ hi
  | .spinAccel dx dy L hi =>
    ω ^ 2 * |(r.pos dx * r.acc dy - r.pos dy * r.acc dx) / (L * L)| ≤ hi

/-! ### The equations as a linear system -/

/-- The matrix of the reactions. -/
noncomputable def Machine.matrix (M : Machine n B) (r : Situation n) :
    Matrix (Fin (3 * B)) (Fin (3 * B)) ℝ :=
  fun k j => (M.reactions j).onBody r (M.bodies (bodyOf k)) (bodyOf k) (k.val % 3)

/-- Mass times acceleration for the square `ω₂` of the speed. -/
noncomputable def Machine.inertia (M : Machine n B) (r : Situation n) (ω₂ : ℝ)
    (k : Fin (3 * B)) : ℝ :=
  match k.val % 3 with
  | 0 => (M.bodies (bodyOf k)).m * ω₂ * r.acc (M.bodies (bodyOf k)).gx -
      (M.bodies (bodyOf k)).m * M.gx
  | 1 => (M.bodies (bodyOf k)).m * ω₂ * r.acc (M.bodies (bodyOf k)).gy -
      (M.bodies (bodyOf k)).m * M.gy
  | _ => (M.bodies (bodyOf k)).I * ω₂ * (M.bodies (bodyOf k)).turn.accR r

/-- The right side of the equations. -/
noncomputable def Machine.rhs (M : Machine n B) (r : Situation n) (ls : List (Load n))
    (φ ω₂ : ℝ) (k : Fin (3 * B)) : ℝ :=
  M.inertia r ω₂ k - loadOn ls φ r (M.bodies (bodyOf k)) (bodyOf k) (k.val % 3)

/-- **The equations of Newton and Euler are linear equations in the reactions.** -/
theorem balance_iff {M : Machine n B} {r : Situation n} {ls : List (Load n)} {φ ω : ℝ}
    {u : Fin (3 * B) → ℝ} :
    M.Balance r ls φ ω u ↔ M.matrix r *ᵥ u = M.rhs r ls φ (ω ^ 2) := by
  have row : ∀ k : Fin (3 * B), (M.matrix r *ᵥ u) k = ∑ j, u j *
      (M.reactions j).onBody r (M.bodies (bodyOf k)) (bodyOf k) (k.val % 3) := fun k => by
    simp only [Matrix.mulVec, dotProduct, Machine.matrix]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro h
    funext k
    obtain ⟨h0, h1, h2⟩ := h (bodyOf k)
    rw [row, Machine.rhs, Machine.inertia]
    have hk : k.val % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : k.val % 3
    · simp only; linarith
    · simp only; linarith
    · simp only; linarith
  · intro h i
    have key : ∀ c : ℕ, c < 3 → ∃ k : Fin (3 * B), bodyOf k = i ∧ k.val % 3 = c := by
      intro c hc
      refine ⟨⟨3 * i + c, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        simp only [bodyOf]
        omega
      · simp only
        omega
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k, h1, h2⟩ := key 0 (by norm_num)
      have := congrFun h k
      rw [row, Machine.rhs, Machine.inertia, h1, h2] at this
      simp only at this
      linarith
    · obtain ⟨k, h1, h2⟩ := key 1 (by norm_num)
      have := congrFun h k
      rw [row, Machine.rhs, Machine.inertia, h1, h2] at this
      simp only at this
      linarith
    · obtain ⟨k, h1, h2⟩ := key 2 (by norm_num)
      have := congrFun h k
      rw [row, Machine.rhs, Machine.inertia, h1, h2] at this
      simp only at this
      linarith

/-! ### Following the motion -/

open Track

/-- The state `t` follows the situation `r` at `s`, with the angle of the crank at `φ` degrees. -/
structure Follows (s : ℝ) (t : State n) (r : Situation n) (φ : ℝ) : Prop where
  /-- `cos θ`. -/
  hc : Mem s (cos r.θ) t.c
  /-- `sin θ`. -/
  hs : Mem s (sin r.θ) t.s
  /-- The joints. -/
  hx : ∀ i : Fin n, Mem s (r.x i) t.x[i]
  /-- Their velocities. -/
  hv : ∀ i : Fin n, Mem s (r.v i) t.v[i]
  /-- Their accelerations. -/
  ha : ∀ i : Fin n, Mem s (r.a i) t.a[i]
  /-- The angle in degrees. -/
  hφ : Mem s φ t.φ

section Follow

variable {s φ : ℝ} {t : State n} {r : Situation n}

lemma mem_neg {x : ℝ} {a : Track} (h : Mem s x a) : Mem s (-x) (a.times (-1)) := by
  have := mem_times (-1) h
  push_cast at this
  simpa using this

lemma mem_linT (hs : |s| ≤ 1) (f : Form n) {c' s' : ℝ} {x : Fin n → ℝ} {ct st : Track}
    {xt : Vector Track n} (hc : Mem s c' ct) (hs' : Mem s s' st)
    (hx : ∀ i : Fin n, Mem s (x i) xt[i]) : Mem s (f.lin c' s' x) (f.linT ct st xt) :=
  mem_add (mem_add (mem_mul hs (mem_ofRat s _) hc) (mem_mul hs (mem_ofRat s _) hs'))
    (mem_sum fun i => mem_mul hs (mem_ofRat s _) (hx i))

lemma mem_evalT (hs : |s| ≤ 1) (f : Form n) {c' s' : ℝ} {x : Fin n → ℝ} {ct st : Track}
    {xt : Vector Track n} (hc : Mem s c' ct) (hs' : Mem s s' st)
    (hx : ∀ i : Fin n, Mem s (x i) xt[i]) : Mem s (f.eval c' s' x) (f.evalT ct st xt) := by
  rw [f.eval_eq]
  exact mem_add (mem_ofRat s _) (mem_linT hs f hc hs' hx)

lemma Follows.pos (hs : |s| ≤ 1) (h : Follows s t r φ) (f : Form n) :
    Mem s (r.pos f) (t.pos f) := mem_evalT hs f h.hc h.hs h.hx

lemma Follows.vel (hs : |s| ≤ 1) (h : Follows s t r φ) (f : Form n) :
    Mem s (r.vel f) (t.vel f) := mem_linT hs f (mem_neg h.hs) h.hc h.hv

lemma Follows.acc (hs : |s| ≤ 1) (h : Follows s t r φ) (f : Form n) :
    Mem s (r.acc f) (t.acc f) := mem_linT hs f (mem_neg h.hc) (mem_neg h.hs) h.ha

lemma Follows.slope (hs : |s| ≤ 1) (h : Follows s t r φ) (m : Measure n) (j : Fin n) :
    Mem s (m.slope (cos r.θ) (sin r.θ) r.x j) (m.slopeT t j) := by
  cases m with
  | lin f => exact mem_ofRat s _
  | dot X₁ Y₁ X₂ Y₂ =>
    exact mem_add (mem_add (mem_mul hs (mem_ofRat s _) (h.pos hs X₂))
      (mem_mul hs (mem_ofRat s _) (h.pos hs X₁)))
      (mem_add (mem_mul hs (mem_ofRat s _) (h.pos hs Y₂))
        (mem_mul hs (mem_ofRat s _) (h.pos hs Y₁)))

lemma Follows.d1 (hs : |s| ≤ 1) (h : Follows s t r φ) (m : Measure n) :
    Mem s (m.d1 (cos r.θ) (sin r.θ) r.x r.v) (m.d1T t) := by
  cases m with
  | lin f => exact h.vel hs f
  | dot X₁ Y₁ X₂ Y₂ =>
    exact mem_add (mem_add (mem_mul hs (h.vel hs X₁) (h.pos hs X₂))
      (mem_mul hs (h.pos hs X₁) (h.vel hs X₂)))
      (mem_add (mem_mul hs (h.vel hs Y₁) (h.pos hs Y₂)) (mem_mul hs (h.pos hs Y₁) (h.vel hs Y₂)))

lemma Follows.d2 (hs : |s| ≤ 1) (h : Follows s t r φ) (m : Measure n) :
    Mem s (m.d2 (cos r.θ) (sin r.θ) r.x r.v r.a) (m.d2T t) := by
  cases m with
  | lin f => exact h.acc hs f
  | dot X₁ Y₁ X₂ Y₂ =>
    have two : ∀ {x : ℝ} {a : Track}, Mem s x a → Mem s (2 * x) (a.times 2) := fun h => by
      have := mem_times 2 h
      push_cast at this
      exact this
    exact mem_add
      (mem_add (mem_add (mem_mul hs (h.acc hs X₁) (h.pos hs X₂))
        (two (mem_mul hs (h.vel hs X₁) (h.vel hs X₂)))) (mem_mul hs (h.pos hs X₁) (h.acc hs X₂)))
      (mem_add (mem_add (mem_mul hs (h.acc hs Y₁) (h.pos hs Y₂))
        (two (mem_mul hs (h.vel hs Y₁) (h.vel hs Y₂)))) (mem_mul hs (h.pos hs Y₁) (h.acc hs Y₂)))

lemma evalR_shiftP (d δ : ℝ) {dq : ℚ} (hd : d = dq) :
    ∀ p : Poly1, Linkage.evalR δ (shiftP dq p) = Linkage.evalR (d + δ) p
  | [] => by simp [shiftP, Linkage.evalR]
  | a :: p => by
    simp only [shiftP, Linkage.evalR_addP, Linkage.evalR_mulP, evalR_shiftP d δ hd p,
      Linkage.evalR, hd]
    push_cast
    ring

lemma evalQR_eq (δ : ℝ) : ∀ p : List ℚ, Track.evalQR δ p = Linkage.evalR δ p
  | [] => rfl
  | a :: p => by simp only [Track.evalQR, Linkage.evalR, evalQR_eq δ p]

/-- A quantity near a polynomial in `δ`, followed over a part of the piece. -/
lemma mem_part (hs : |s| ≤ 1) {x : ℝ} {d h err : ℚ} {p : Poly1}
    (hx : |x - Linkage.evalR (d + h * s) p| ≤ err) : Mem s x (ofPoly h (shiftP d p) err) := by
  refine mem_ofPoly hs ?_
  rw [evalQR_eq, evalR_shiftP (d : ℝ) _ rfl]
  exact hx

end Follow

/-! ### The angle in degrees -/

lemma hasDerivAt_evalR (δ : ℝ) : ∀ p : Poly1, ∃ q, HasDerivAt (fun δ => Linkage.evalR δ p) q δ
  | [] => ⟨0, hasDerivAt_const _ _⟩
  | a :: p => by
    obtain ⟨q, hq⟩ := hasDerivAt_evalR δ p
    exact ⟨_, ((hasDerivAt_id δ).mul hq).const_add (a : ℝ)⟩

lemma hasDerivAt_integral (δ : ℝ) (p : Poly1) :
    HasDerivAt (fun δ => Linkage.evalR δ (integral p)) (Linkage.evalR δ p) δ := by
  have key : ∀ (p : Poly1) (k : ℕ), HasDerivAt
      (fun δ => δ ^ (k + 1) * Linkage.evalR δ (integral.go (k + 1) p))
      (δ ^ k * Linkage.evalR δ p) δ := by
    intro p
    induction p with
    | nil => intro k; simpa [integral.go, Linkage.evalR] using hasDerivAt_const δ (0 : ℝ)
    | cons a p ih =>
      intro k
      have h1 := ((hasDerivAt_pow (k + 1) δ).mul_const ((a / (k + 1 : ℕ) : ℚ) : ℝ)).add (ih (k + 1))
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have e : (fun δ : ℝ => δ ^ (k + 1) * Linkage.evalR δ (integral.go (k + 1) (a :: p))) =
          (fun δ : ℝ => δ ^ (k + 1) * ((a / (k + 1 : ℕ) : ℚ) : ℝ)) +
            fun δ => δ ^ (k + 1 + 1) * Linkage.evalR δ (integral.go (k + 1 + 1) p) := by
        funext η
        simp only [integral.go, Linkage.evalR, Pi.add_apply]
        ring
      rw [e]
      refine h1.congr_deriv ?_
      simp only [Linkage.evalR, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  have h := key p 0
  have e : (fun δ => Linkage.evalR δ (integral p)) =
      fun δ : ℝ => δ ^ (0 + 1) * Linkage.evalR δ (integral.go (0 + 1) p) := by
    funext η
    simp [integral, Linkage.evalR]
  rw [e]
  simpa using h

lemma turnDegrees_bounds : ((turnDegrees : ℚ) : ℝ) ≤ 360 / π ∧
    360 / π ≤ ((turnDegrees + turnDegreesError : ℚ) : ℝ) ∧ (0 : ℝ) < turnDegrees := by
  have h1 := TrigBounds.piLo_lt
  have h2 := TrigBounds.lt_piHi
  have h0 : (0 : ℝ) < TrigBounds.piLo := by simp only [TrigBounds.piLo]; norm_num
  have e : turnDegrees + turnDegreesError = 360 / TrigBounds.piLo := by
    simp only [turnDegrees, turnDegreesError]; ring
  rw [e]
  simp only [turnDegrees]
  push_cast
  exact ⟨div_le_div_of_nonneg_left (by norm_num) pi_pos h2.le,
    div_le_div_of_nonneg_left (by norm_num) h0 h1.le, div_pos (by norm_num) (pi_pos.trans h2)⟩

/-- **The angle of the crank in degrees** is followed over a piece. -/
lemma angle_near {S : System n} {p : Piece n} {k : ℕ} (hg : p.Good S) (hk : Fits p k) {θ : ℝ}
    (hθ : θ ∈ Icc (p.first k) (p.last k)) :
    |θ * 180 / π - 180 * k - Linkage.evalR (p.off k θ) p.angleP| ≤ p.angleError := by
  obtain ⟨hc0, hc1, hcpos⟩ := turnDegrees_bounds
  obtain ⟨hδ, -⟩ := off_spec hk hθ
  set δ₀ := p.off k θ
  have harc : θ = k * π + 2 * arctan (p.t₀ + δ₀) := by
    have := (param_bounds hθ).2.2
    have e : (p.t₀ : ℝ) + δ₀ = param k θ := by simp [δ₀, Piece.off]
    rw [e, this]; ring
  set C := 360 / π with hC
  let F : ℝ → ℝ := fun δ => C * arctan (p.t₀ + δ) - Linkage.evalR δ p.angleP
  have e1 : θ * 180 / π - 180 * k - Linkage.evalR δ₀ p.angleP = F δ₀ := by
    simp only [F, hC]
    rw [harc]
    field_simp
    ring
  have hh : (0 : ℝ) ≤ p.h := by exact_mod_cast hg.h_nonneg
  set E : ℝ := ((turnDegrees + turnDegreesError : ℚ) : ℝ) * p.turnError +
    turnDegreesError * bnd p.h p.u with hE
  have hε : (0 : ℝ) ≤ turnDegreesError := by
    have := hc0.trans hc1
    push_cast at this
    linarith
  -- The derivative of the difference.
  have hder : ∀ δ ∈ Icc (-(p.h : ℝ)) p.h, HasDerivWithinAt F
      (C * (1 / (1 + (p.t₀ + δ) ^ 2)) - turnDegrees * Linkage.evalR δ p.u)
      (Icc (-(p.h : ℝ)) p.h) δ := by
    intro δ _
    have h1 : HasDerivAt (fun δ : ℝ => arctan (p.t₀ + δ)) (1 / (1 + (p.t₀ + δ) ^ 2)) δ := by
      have := ((hasDerivAt_id δ).const_add (p.t₀ : ℝ)).arctan
      simpa using this
    have h2 : HasDerivAt (fun δ => Linkage.evalR δ p.angleP)
        (turnDegrees * Linkage.evalR δ p.u) δ := by
      have := ((hasDerivAt_integral δ p.u).const_mul (turnDegrees : ℝ)).const_add
        (Linkage.evalR 0 [p.middleAngle.1])
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)
      simp [Piece.angleP, Linkage.evalR_addP, Linkage.evalR_smulP, Linkage.evalR]
    exact ((h1.const_mul C).sub h2).hasDerivWithinAt
  have hbd : ∀ δ ∈ Icc (-(p.h : ℝ)) p.h,
      ‖C * (1 / (1 + (p.t₀ + δ) ^ 2)) - turnDegrees * Linkage.evalR δ p.u‖ ≤ E := by
    intro δ hδ'
    have hδa : |δ| ≤ p.h := abs_le.2 hδ'
    have ht : |(p.t₀ : ℝ) + δ| ≤ 1 := by
      have h1 := Rat.cast_le (K := ℝ).2 hg.lo
      have h2 := Rat.cast_le (K := ℝ).2 hg.hi
      push_cast at h1 h2
      exact abs_le.2 ⟨by linarith [hδ'.1], by linarith [hδ'.2]⟩
    set U := 1 / (1 + ((p.t₀ : ℝ) + δ) ^ 2)
    have hu := (Piece.dir_err (p := p) (c := p.sgn * (2 * U - 1))
      (s := p.sgn * (2 * (p.t₀ + δ) * U)) hδa ht ⟨rfl, rfl⟩).1
    have e2 : (p.sgn : ℝ) * (2 * U - 1) - Linkage.evalR δ p.cosP =
        p.sgn * (2 * (U - Linkage.evalR δ p.u)) := by
      simp only [Piece.cosP, Linkage.evalR_smulP, Linkage.evalR_addP]
      simp [Linkage.evalR]
      ring
    rw [e2, abs_mul, Piece.abs_sgn, one_mul, abs_mul, abs_two] at hu
    have hb := abs_evalR_le hδa p.u
    have e3 : C * U - turnDegrees * Linkage.evalR δ p.u =
        C * (U - Linkage.evalR δ p.u) + (C - turnDegrees) * Linkage.evalR δ p.u := by ring
    rw [Real.norm_eq_abs, e3]
    have hCp : 0 < C := hcpos.trans_le hc0
    have h3 : |C - turnDegrees| ≤ turnDegreesError := by
      rw [abs_of_nonneg (by linarith)]
      push_cast at hc1
      linarith
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hCp]
      have h4 : |U - Linkage.evalR δ p.u| ≤ p.turnError := by
        have := abs_nonneg (U - Linkage.evalR δ p.u)
        linarith
      exact mul_le_mul hc1 h4 (abs_nonneg _) (hCp.le.trans hc1)
    · rw [abs_mul]
      exact mul_le_mul h3 hb (abs_nonneg _) hε
  have h0m : (0 : ℝ) ∈ Icc (-(p.h : ℝ)) p.h := ⟨by linarith, hh⟩
  have hmv := (convex_Icc (-(p.h : ℝ)) p.h).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    h0m (abs_le.1 hδ)
  -- The value in the middle.
  have hF0 : |F 0| ≤ ((p.middleAngle.2 - p.middleAngle.1 : ℚ) : ℝ) := by
    have h1 := TrigBounds.atanLo_le p.t₀
    have h2 := TrigBounds.le_atanHi p.t₀
    have e0 : F 0 = C * arctan p.t₀ - p.middleAngle.1 := by
      simp [F, Piece.angleP, Linkage.evalR_addP, Linkage.evalR_smulP, integral, Linkage.evalR]
    have hCp : 0 < C := hcpos.trans_le hc0
    have lo : ((p.middleAngle.1 : ℚ) : ℝ) ≤ C * arctan p.t₀ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hCp.le)
      simp only [Piece.middleAngle, TrigBounds.atanLoQ_eq]
      push_cast
      rcases le_total 0 ((TrigBounds.atanLo p.t₀ : ℚ) : ℝ) with h | h
      · exact (min_le_left _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hc0 h)
      · refine (min_le_right _ _).trans ?_
        rw [mul_comm]
        push_cast at hc1
        exact mul_le_mul_of_nonpos_right hc1 h
    have hi : C * arctan p.t₀ ≤ ((p.middleAngle.2 : ℚ) : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_left h2 hCp.le) ?_
      simp only [Piece.middleAngle, TrigBounds.atanHiQ_eq]
      push_cast
      push_cast at hc1
      rcases le_total 0 ((TrigBounds.atanHi p.t₀ : ℚ) : ℝ) with h | h
      · refine le_trans ?_ (le_max_right _ _)
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left hc1 h
      · refine le_trans ?_ (le_max_left _ _)
        rw [mul_comm C]
        exact mul_le_mul_of_nonpos_left hc0 h
    rw [e0, abs_of_nonneg (by linarith)]
    push_cast
    linarith
  rw [e1]
  have h5 : |F δ₀ - F 0| ≤ E * |δ₀ - 0| := hmv
  rw [sub_zero] at h5
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hbd 0 h0m)
  calc |F δ₀| = |(F δ₀ - F 0) + F 0| := by ring_nf
    _ ≤ E * p.h + ((p.middleAngle.2 - p.middleAngle.1 : ℚ) : ℝ) :=
      (abs_add_le _ _).trans (add_le_add (h5.trans (mul_le_mul_of_nonneg_left hδ hE0)) hF0)
    _ = p.angleError := by
      simp only [Piece.angleError, hE]
      push_cast
      ring

/-! ### The state over a part of a piece -/

/-- The situation of a motion at an angle. -/
noncomputable def situation (S : System n) (θ : ℝ) (x : Fin n → ℝ) : Situation n :=
  ⟨θ, x, S.speed θ x, S.accel θ x⟩

/-- **Velocities, accelerations and the angle are followed** over a part of a piece. -/
theorem stateOf_spec {S : System n} {p : Piece n} {k : ℕ} (hg : p.Good S) (hk : Fits p k) {θ : ℝ}
    (hθ : θ ∈ Icc (p.first k) (p.last k)) {x : Fin n → ℝ}
    (hx : Tube.Near p.wR (p.centre (p.off k θ)) (p.tight S) x) (hJ : (S.jac θ x).det ≠ 0)
    {d h : ℚ} {s : ℝ} (hs : |s| ≤ 1) (hd : p.off k θ = d + h * s) {gv ga : Guess n} {t : State n}
    (ht : stateOf S p (p.tight S) k d h gv ga = some t) :
    Follows s t (situation S θ x) (θ * 180 / π) := by
  obtain ⟨hδ, hdir⟩ := off_spec hk hθ
  have ht1 : |(p.t₀ : ℝ) + p.off k θ| ≤ 1 := by
    have h1 := Rat.cast_le (K := ℝ).2 hg.lo
    have h2 := Rat.cast_le (K := ℝ).2 hg.hi
    push_cast at h1 h2
    obtain ⟨a, b⟩ := abs_le.1 hδ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hc, hs'⟩ := Piece.dir_err hδ ht1 hdir
  have ha := angle_near hg hk hθ
  rw [hd] at hc hs' ha hx
  -- The state without velocities.
  have h0 : Follows s (stateStart p (p.tight S) k d h) ⟨θ, x, 0, 0⟩ (θ * 180 / π) := by
    refine ⟨mem_part hs hc, mem_part hs hs', fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
    · have h1 := hx i
      simp only [Piece.centre, Piece.wR] at h1
      simp only [stateStart, Fin.getElem_fin, Vector.getElem_ofFn]
      refine mem_part hs ?_
      rw [Rat.cast_mul]
      exact h1
    · simp [stateStart, zeros, mem_zero_iff]
    · simp [stateStart, zeros, mem_zero_iff]
    · have h1 := mem_ofRat s (180 * k)
      have h2 : Mem s (θ * 180 / π - 180 * k) (ofPoly h (shiftP d p.angleP) p.angleError) :=
        mem_part hs ha
      have h3 := mem_add h1 h2
      push_cast at h3
      rw [add_sub_cancel] at h3
      exact h3
  have hA : ∀ k' j : Fin n, Mem s (S.jac θ x k' j)
      ((slopesT S (stateStart p (p.tight S) k d h))[k'][j]) := fun k' j => by
    have e : (slopesT S (stateStart p (p.tight S) k d h))[k'][j] =
        (S.m k').slopeT (stateStart p (p.tight S) k d h) j := by simp [slopesT]
    rw [e]
    exact h0.slope hs (S.m k') j
  simp only [stateOf] at ht
  split at ht
  · exact absurd ht (by simp)
  next v hv =>
  split at ht
  · exact absurd ht (by simp)
  next a haa =>
  have hsp := (solve_spec hs hv (Ar := S.jac θ x)
    (br := fun k' => -(S.m k').d1 (cos θ) (sin θ) x 0) hA
    fun k' => mem_neg (h0.d1 hs (S.m k'))).2 _ (jac_speed hJ)
  have h1 : Follows s { stateStart p (p.tight S) k d h with v := v }
      ⟨θ, x, S.speed θ x, 0⟩ (θ * 180 / π) := ⟨h0.hc, h0.hs, h0.hx, hsp, h0.ha, h0.hφ⟩
  have hac := (solve_spec hs haa (Ar := S.jac θ x)
    (br := fun k' => -(S.m k').d2 (cos θ) (sin θ) x (S.speed θ x) 0) hA
    fun k' => mem_neg (h1.d2 hs (S.m k'))).2 _ (jac_accel hJ)
  rw [← Option.some_inj.1 ht]
  exact ⟨h1.hc, h1.hs, h1.hx, h1.hv, hac, h1.hφ⟩

/-! ### The equations, followed -/

section Equations

variable {s φ : ℝ} {t : State n} {r : Situation n} {M : Machine n B}

lemma Follows.part (hs : |s| ≤ 1) (h : Follows s t r φ) (w : Wrench n) (b : Body n) (axis : ℕ) :
    Mem s (w.partR r b axis) (w.part t b axis) := by
  rcases axis with _ | _ | axis
  · exact mem_ofRat s _
  · exact mem_ofRat s _
  · exact mem_add (mem_sub (mem_mul hs (mem_ofRat s _) (mem_sub (h.pos hs _) (h.pos hs _)))
      (mem_mul hs (mem_ofRat s _) (mem_sub (h.pos hs _) (h.pos hs _)))) (mem_ofRat s _)

lemma Follows.entry (hs : |s| ≤ 1) (h : Follows s t r φ) (k j : Fin (3 * B)) :
    Mem s (M.matrix r k j) (M.entry t k j) := by
  simp only [Machine.matrix, Reaction.onBody, Machine.entry]
  split_ifs
  · exact h.part hs _ _ _
  · exact mem_neg (h.part hs _ _ _)
  · rw [mem_zero_iff]

lemma Follows.loads (hs : |s| ≤ 1) (h : Follows s t r φ) {φ' : ℝ} {ψ : Track} (hψ : Mem s φ' ψ)
    (ls : List (Load n)) (k : Fin (3 * B)) :
    Mem s (loadOn ls φ' r (M.bodies (bodyOf k)) (bodyOf k) (k.val % 3)) (M.loadT t ψ ls k) := by
  simp only [loadOn, Machine.loadT]
  induction ls with
  | nil => simp [mem_zero_iff]
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    split_ifs
    · exact mem_add (mem_mul hs (mem_add (mem_ofRat s _) (mem_mul hs (mem_ofRat s _) hψ))
        (h.part hs _ _ _)) ih
    · rw [zero_add]; exact ih

lemma Follows.turn (hs : |s| ≤ 1) (h : Follows s t r φ) (b : Turn n) :
    Mem s (b.accR r) (b.accT t) := by
  cases b with
  | none => simp [Turn.accR, Turn.accT, mem_zero_iff]
  | crank => simp [Turn.accR, Turn.accT, mem_zero_iff]
  | rod dx dy L =>
    have := mem_mul hs (mem_ofRat s (1 / (L * L)))
      (mem_sub (mem_mul hs (h.pos hs dx) (h.acc hs dy)) (mem_mul hs (h.pos hs dy) (h.acc hs dx)))
    simp only [Turn.accR, Turn.accT]
    convert this using 1
    push_cast
    ring

lemma Follows.rhs (hs : |s| ≤ 1) (h : Follows s t r φ) {φ' : ℝ} {ψ : Track} (hψ : Mem s φ' ψ)
    (ls : List (Load n)) (ω₂ : ℚ) (k : Fin (3 * B)) :
    Mem s (M.rhs r ls φ' ω₂ k) (M.rhsT t ψ ls ω₂ k) := by
  simp only [Machine.rhs, Machine.rhsT]
  refine mem_sub ?_ (h.loads hs hψ ls k)
  have q : ∀ a b : ℚ, Mem s ((a : ℝ) * b) (ofRat (a * b)) := fun a b => by
    have := mem_ofRat s (a * b)
    push_cast at this
    exact this
  unfold Machine.inertia
  generalize k.val % 3 = c
  rcases c with _ | _ | c
  · exact mem_sub (mem_mul hs (q _ _) (h.acc hs _)) (q _ _)
  · exact mem_sub (mem_mul hs (q _ _) (h.acc hs _)) (q _ _)
  · exact mem_mul hs (q _ _) (h.turn hs _)

/-! ### Limits -/

lemma mem_combine (hs : |s| ≤ 1) {m : ℕ} (c : Fin m → ℚ) {u : Fin m → ℝ} {ut : Vector Track m}
    (hu : ∀ i : Fin m, Mem s (u i) ut[i]) : Mem s (∑ j, c j * u j) (combineT c ut) :=
  mem_sum fun j => mem_mul hs (mem_ofRat s _) (hu j)

/-- The part of a limit that speaks of the reactions. -/
def ForceLimit.HoldsForce {m : ℕ} (u : Fin m → ℝ) : ForceLimit n m → Prop
  | .size cx cy hi => (∑ j, cx j * u j) ^ 2 + (∑ j, cy j * u j) ^ 2 ≤ (hi : ℝ) ^ 2
  | .value c lo hi => (∀ a ∈ lo, (a : ℝ) ≤ ∑ j, c j * u j) ∧ ∀ b ∈ hi, ∑ j, c j * u j ≤ (b : ℝ)
  | _ => True

lemma forceOk_spec (hs : |s| ≤ 1) {m : ℕ} {l : ForceLimit n m} {u : Fin m → ℝ}
    {ut : Vector Track m} (hu : ∀ i : Fin m, Mem s (u i) ut[i]) (h : l.forceOk ut = true) :
    l.HoldsForce u := by
  cases l with
  | size cx cy hi =>
    have a := mem_combine hs cx hu
    have b := mem_combine hs cy hu
    have := Track.below_spec hs h (mem_add (mem_mul hs a a) (mem_mul hs b b))
    simp only [ForceLimit.HoldsForce]
    push_cast at this
    nlinarith
  | value c lo hi =>
    have a := mem_combine hs c hu
    simp only [ForceLimit.forceOk, Bool.and_eq_true] at h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [Option.mem_def.1 hx] at h; exact above_spec hs h.1 a
    · rw [Option.mem_def.1 hx] at h; exact Track.below_spec hs h.2 a
  | speed => trivial
  | accel => trivial
  | spin => trivial
  | spinAccel => trivial

/-- Between two sets of reactions that keep a limit, a mean keeps it too. -/
lemma holdsForce_mean {m : ℕ} {l : ForceLimit n m} {u₀ u₁ : Fin m → ℝ} (h₀ : l.HoldsForce u₀)
    (h₁ : l.HoldsForce u₁) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    l.HoldsForce fun j => (1 - c) * u₀ j + c * u₁ j := by
  have e : ∀ k : Fin m → ℚ, ∑ j, (k j : ℝ) * ((1 - c) * u₀ j + c * u₁ j) =
      (1 - c) * ∑ j, k j * u₀ j + c * ∑ j, k j * u₁ j := fun k => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc1' : 0 ≤ 1 - c := by linarith
  cases l with
  | size cx cy hi =>
    simp only [ForceLimit.HoldsForce, e] at *
    set A₀ := ∑ j, (cx j : ℝ) * u₀ j
    set A₁ := ∑ j, (cx j : ℝ) * u₁ j
    set B₀ := ∑ j, (cy j : ℝ) * u₀ j
    set B₁ := ∑ j, (cy j : ℝ) * u₁ j
    have i1 : ((1 - c) * A₀ + c * A₁) ^ 2 + ((1 - c) * B₀ + c * B₁) ^ 2 =
        (1 - c) * (A₀ ^ 2 + B₀ ^ 2) + c * (A₁ ^ 2 + B₁ ^ 2) -
          c * (1 - c) * ((A₀ - A₁) ^ 2 + (B₀ - B₁) ^ 2) := by ring
    have i2 : 0 ≤ c * (1 - c) * ((A₀ - A₁) ^ 2 + (B₀ - B₁) ^ 2) := by positivity
    have i3 := mul_le_mul_of_nonneg_left h₀ hc1'
    have i4 := mul_le_mul_of_nonneg_left h₁ hc0
    rw [i1]
    linarith
  | value k lo hi =>
    simp only [ForceLimit.HoldsForce, e] at *
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have i3 := mul_le_mul_of_nonneg_left (h₀.1 x hx) hc1'
      have i4 := mul_le_mul_of_nonneg_left (h₁.1 x hx) hc0
      linarith
    · have i3 := mul_le_mul_of_nonneg_left (h₀.2 x hx) hc1'
      have i4 := mul_le_mul_of_nonneg_left (h₁.2 x hx) hc0
      linarith
  | speed => trivial
  | accel => trivial
  | spin => trivial
  | spinAccel => trivial

/-- A square below `(hi / k)²`: `k` times the root is below `hi`. -/
lemma mul_sqrt_le {k k' z hi : ℝ} (hkk : k ≤ k') (hk' : 0 < k') (hh : 0 ≤ hi)
    (h : z ≤ hi * hi / (k' * k')) : k * sqrt z ≤ hi := by
  have h1 : sqrt z ≤ hi / k' := by
    refine sqrt_le_iff.2 ⟨by positivity, h.trans (le_of_eq ?_)⟩
    rw [div_pow, pow_two, pow_two]
  calc k * sqrt z ≤ k' * (hi / k') := mul_le_mul hkk h1 (sqrt_nonneg _) hk'.le
    _ = hi := mul_div_cancel₀ _ hk'.ne'

lemma mul_abs_div_le {k k' z hi L : ℝ} (hkk : k ≤ k') (hk' : 0 < k')
    (hL : 0 < L) (h1 : z ≤ hi * (L * L) / k') (h2 : -(hi * (L * L) / k') ≤ z) :
    k * |z / (L * L)| ≤ hi := by
  have hLL : 0 < L * L := mul_pos hL hL
  have h3 : |z / (L * L)| ≤ hi / k' := by
    rw [abs_div, abs_of_pos hLL, div_le_iff₀ hLL]
    refine (abs_le.2 ⟨h2, h1⟩).trans (le_of_eq ?_)
    ring
  calc k * |z / (L * L)| ≤ k' * (hi / k') := mul_le_mul hkk h3 (abs_nonneg _) hk'.le
    _ = hi := mul_div_cancel₀ _ hk'.ne'

/-- A limit holds, from the check of its two parts. -/
lemma holds_of {m : ℕ} (hs : |s| ≤ 1) (h : Follows s t r φ) {l : ForceLimit n m}
    (hv : l.valid = true) {ω₁ : ℚ} (hω₁ : 0 < ω₁) (hm : l.motionOk t ω₁ = true) {ω : ℝ}
    (h0 : 0 ≤ ω) (h1 : ω ≤ ω₁) {u : Fin m → ℝ} (hu : l.HoldsForce u) : l.Holds r ω u := by
  have hω' : (0 : ℝ) < ω₁ := by exact_mod_cast hω₁
  have sq : ω ^ 2 ≤ (ω₁ : ℝ) * ω₁ := by nlinarith
  cases l with
  | size cx cy hi =>
    simp only [ForceLimit.valid, decide_eq_true_eq] at hv
    exact sqrt_le_iff.2 ⟨by exact_mod_cast hv, hu⟩
  | value c lo hi => exact hu
  | speed x y hi =>
    simp only [ForceLimit.valid, decide_eq_true_eq] at hv
    have := Track.below_spec hs hm (mem_add (mem_mul hs (h.vel hs x) (h.vel hs x))
      (mem_mul hs (h.vel hs y) (h.vel hs y)))
    push_cast at this
    refine mul_sqrt_le h1 hω' (by exact_mod_cast hv) ?_
    rw [pow_two, pow_two]; exact this
  | accel x y hi =>
    simp only [ForceLimit.valid, decide_eq_true_eq] at hv
    have := Track.below_spec hs hm (mem_add (mem_mul hs (h.acc hs x) (h.acc hs x))
      (mem_mul hs (h.acc hs y) (h.acc hs y)))
    push_cast at this
    refine mul_sqrt_le sq (by positivity) (by exact_mod_cast hv) ?_
    rw [pow_two (r.acc x), pow_two (r.acc y)]; exact this
  | spin dx dy L hi =>
    simp only [ForceLimit.valid, decide_eq_true_eq] at hv
    simp only [ForceLimit.motionOk, Bool.and_eq_true] at hm
    have hz := mem_sub (mem_mul hs (h.pos hs dx) (h.vel hs dy))
      (mem_mul hs (h.pos hs dy) (h.vel hs dx))
    have a := Track.below_spec hs hm.1 hz
    have b := above_spec hs hm.2 hz
    push_cast at a b
    exact mul_abs_div_le h1 hω' (by exact_mod_cast hv.1) a b
  | spinAccel dx dy L hi =>
    simp only [ForceLimit.valid, decide_eq_true_eq] at hv
    simp only [ForceLimit.motionOk, Bool.and_eq_true] at hm
    have hz := mem_sub (mem_mul hs (h.pos hs dx) (h.acc hs dy))
      (mem_mul hs (h.pos hs dy) (h.acc hs dx))
    have a := Track.below_spec hs hm.1 hz
    have b := above_spec hs hm.2 hz
    push_cast at a b
    exact mul_abs_div_le sq (by positivity) (by exact_mod_cast hv.1) a b

/-! ### The check of a part of a piece -/

lemma casesOk_spec {A : Fin (3 * B) → Fin (3 * B) → Track} {Ls : List (ForceLimit n (3 * B))} :
    ∀ {qs : List (Case n)} {gs : List (Guess (3 * B))}, casesOk M t A Ls qs gs = true →
      ∀ q ∈ qs, ∃ g : Guess (3 * B), ∃ u,
        g.solve A (M.rhsT t (t.φ.sub (ofRat (360 * q.z))) q.sector.loads q.ω₂) = some u ∧
          ∀ l ∈ Ls, l.forceOk u = true
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [casesOk] at h
  | q :: qs, g :: gs, h => by
    simp only [casesOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | h'
    · revert h1
      split
      next u hu =>
        intro h1
        exact ⟨g, u, hu, by simpa using h1⟩
      next => simp
    · exact casesOk_spec h2 q' h'

/-- The right side of the equations is linear in the square of the speed. -/
lemma rhs_mean (ls : List (Load n)) (φ' a b c : ℝ) (k : Fin (3 * B)) :
    M.rhs r ls φ' ((1 - c) * a + c * b) k =
      (1 - c) * M.rhs r ls φ' a k + c * M.rhs r ls φ' b k := by
  simp only [Machine.rhs, Machine.inertia]
  split <;> ring

end Equations

/-- What holds at one angle and one speed: for the loads of a sector, there is exactly one set of
reactions that obeys the equations of Newton and Euler, and it keeps every limit. -/
def Machine.Bears (M : Machine n B) (Ls : List (ForceLimit n (3 * B))) (r : Situation n)
    (ls : List (Load n)) (φ ω : ℝ) : Prop :=
  ∃ u, M.Balance r ls φ ω u ∧ (∀ u', M.Balance r ls φ ω u' → u' = u) ∧ ∀ l ∈ Ls, l.Holds r ω u

/-- What holds depends only on where the points are and how they move. -/
theorem Machine.bears_congr {M : Machine n B} {Ls : List (ForceLimit n (3 * B))}
    {r r' : Situation n} (h₀ : r.pos = r'.pos) (h₁ : r.vel = r'.vel) (h₂ : r.acc = r'.acc)
    {ls : List (Load n)} {φ ω : ℝ} : M.Bears Ls r ls φ ω ↔ M.Bears Ls r' ls φ ω := by
  have e1 : ∀ (w : Wrench n) (b : Body n) (c : ℕ), w.partR r b c = w.partR r' b c := fun w b c => by
    simp only [Wrench.partR, h₀]
  have e2 : ∀ (q : Reaction n) (b : Body n) (i c : ℕ), q.onBody r b i c = q.onBody r' b i c :=
    fun q b i c => by simp only [Reaction.onBody, e1]
  have e3 : ∀ (b : Body n) (i c : ℕ), loadOn ls φ r b i c = loadOn ls φ r' b i c := fun b i c => by
    simp only [loadOn, e1]
  have e4 : ∀ b : Turn n, b.accR r = b.accR r' := fun b => by
    cases b <;> simp only [Turn.accR, h₀, h₂]
  have e5 : ∀ u, M.Balance r ls φ ω u ↔ M.Balance r' ls φ ω u := fun u => by
    simp only [Machine.Balance, e2, e3, e4, h₂]
  have e6 : ∀ (l : ForceLimit n (3 * B)) (u : Fin (3 * B) → ℝ),
      l.Holds r ω u ↔ l.Holds r' ω u := fun l u => by
    cases l <;> simp only [ForceLimit.Holds, h₀, h₁, h₂]
  simp only [Machine.Bears, e5, e6]

/-- **Forces at every angle of a piece.** For every angle `θ` of a covered piece, every speed `ω`
between `ω₀` and `ω₁` and every sector of the loads in which the crank may be, there is exactly one
set of reactions, and every limit holds. -/
theorem ForceCovered.spec {S : System n} {M : Machine n B} {Ls : List (ForceLimit n (3 * B))}
    {ω₀ ω₁ : ℚ} (hω₀ : 0 ≤ ω₀) (hω₁ : 0 < ω₁) (hv : ∀ l ∈ Ls, l.valid = true) {p : Piece n}
    {k : ℕ} (hg : p.Good S) (hk : Fits p k) {lo hi : ℚ}
    (hc : ForceCovered S M Ls ω₀ ω₁ p (p.tight S) k lo hi) {θ : ℝ}
    (hθ : θ ∈ Icc (p.first k) (p.last k)) (h1 : (lo : ℝ) ≤ p.off k θ) (h2 : p.off k θ ≤ hi)
    {x : Fin n → ℝ} (hx : Tube.Near p.wR (p.centre (p.off k θ)) (p.tight S) x)
    (hJ : (S.jac θ x).det ≠ 0) {ω : ℝ} (hω : (ω₀ : ℝ) ≤ ω) (hω' : ω ≤ ω₁) {σ : Sector n}
    (hσ : σ ∈ M.sectors) {z : ℤ} (hz : z = -1 ∨ z = 0 ∨ z = 1)
    (hφ : (σ.lo : ℝ) ≤ θ * 180 / π - 360 * z) (hφ' : θ * 180 / π - 360 * z ≤ σ.hi) :
    M.Bears Ls (situation S θ x) σ.loads (θ * 180 / π - 360 * z) ω := by
  induction hc with
  | cut lo hi m _ _ ih₁ ih₂ =>
    rcases le_total (p.off k θ) m with h | h
    · exact ih₁ h1 h
    · exact ih₂ h h2
  | leaf lo hi g h =>
    simp only [forceLeafOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hh, -⟩, h⟩ := h
    have hh' : (0 : ℝ) < ((hi - lo) / 2 : ℚ) := by exact_mod_cast hh
    -- The place in the part.
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (p.off k θ - ((lo + hi) / 2 : ℚ)) / ((hi - lo) / 2 : ℚ) :=
      ⟨_, rfl⟩
    have hd : p.off k θ = ((lo + hi) / 2 : ℚ) + ((hi - lo) / 2 : ℚ) * s := by
      rw [hs, mul_div_cancel₀ _ hh'.ne']; ring
    have hs1 : |s| ≤ 1 := by
      rw [hs, abs_div, abs_of_pos hh', div_le_one hh', abs_le]
      push_cast
      constructor <;> linarith
    revert h
    split
    · simp
    next t ht =>
    intro h
    have hf := stateOf_spec hg hk hθ hx hJ hs1 hd ht
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hm, hcs⟩ := h
    set r := situation S θ x
    -- The sector is among the cases.
    have hout : outside t.φ σ z = false := by
      by_contra hne
      have hne' : outside t.φ σ z = true := by simpa using hne
      simp only [outside, Bool.or_eq_true] at hne'
      have hmar : (0 : ℝ) < sectorMargin := by simp only [sectorMargin]; norm_num
      rcases hne' with h' | h'
      · have := above_spec hs1 h' hf.hφ
        push_cast at this
        linarith
      · have := Track.below_spec hs1 h' hf.hφ
        push_cast at this
        linarith
    have mem₀ : (⟨σ, z, ω₀ * ω₀⟩ : Case n) ∈ casesOf M t.φ ω₀ ω₁ := by
      simp only [casesOf, List.mem_flatMap]
      exact ⟨σ, hσ, z, by simpa using hz, by simp [hout]⟩
    have mem₁ : (⟨σ, z, ω₁ * ω₁⟩ : Case n) ∈ casesOf M t.φ ω₀ ω₁ := by
      simp only [casesOf, List.mem_flatMap]
      refine ⟨σ, hσ, z, by simpa using hz, ?_⟩
      by_cases he : ω₀ = ω₁
      · simp [hout, he]
      · simp [hout, he]
    have hψ : Mem s (θ * 180 / π - 360 * z) (t.φ.sub (ofRat (360 * z))) := by
      have := mem_sub hf.hφ (mem_ofRat s (360 * z))
      push_cast at this
      exact this
    have hE : ∀ i j : Fin (3 * B), Mem s (M.matrix r i j) ((Vector.ofFn fun k => Vector.ofFn
        fun j => M.entry t k j : Vector (Vector Track (3 * B)) (3 * B))[i][j]) := fun i j => by
      have := hf.entry (M := M) hs1 i j
      simpa using this
    -- The reactions at the two ends of the speeds.
    have ends : ∀ ω₂ : ℚ, (⟨σ, z, ω₂⟩ : Case n) ∈ casesOf M t.φ ω₀ ω₁ →
        (M.matrix r).det ≠ 0 ∧ ∀ u, M.matrix r *ᵥ u = M.rhs r σ.loads (θ * 180 / π - 360 * z) ω₂ →
          ∀ l ∈ Ls, l.HoldsForce u := by
      intro ω₂ hmem
      obtain ⟨g', ut, hsol, hl⟩ := casesOk_spec hcs _ hmem
      obtain ⟨hdet, hu⟩ := solve_spec hs1 hsol hE fun i => hf.rhs hs1 hψ σ.loads ω₂ i
      exact ⟨hdet, fun u hu' l hl' => forceOk_spec hs1 (hu u hu') (hl l hl')⟩
    obtain ⟨hdet, he₀⟩ := ends _ mem₀
    obtain ⟨-, he₁⟩ := ends _ mem₁
    have hunit := isUnit_iff_ne_zero.2 hdet
    let sol : ℝ → Fin (3 * B) → ℝ := fun ω₂ =>
      (M.matrix r)⁻¹ *ᵥ M.rhs r σ.loads (θ * 180 / π - 360 * z) ω₂
    have hsol : ∀ ω₂, M.matrix r *ᵥ sol ω₂ = M.rhs r σ.loads (θ * 180 / π - 360 * z) ω₂ :=
      fun ω₂ => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    -- The square of the speed is a mean of those at the ends.
    have h00 : (0 : ℝ) ≤ ω₀ := by exact_mod_cast hω₀
    have hω0 : 0 ≤ ω := h00.trans hω
    obtain ⟨c, hc0, hc1, hcω⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        ω ^ 2 = (1 - c) * ((ω₀ * ω₀ : ℚ) : ℝ) + c * ((ω₁ * ω₁ : ℚ) : ℝ) := by
      push_cast
      rcases (hω.trans hω').eq_or_lt with he | hlt
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        have : ω = ω₀ := le_antisymm (by rw [he]; exact hω') hω
        rw [this]; ring
      · have hpos : (0 : ℝ) < ω₁ * ω₁ - ω₀ * ω₀ := by nlinarith
        refine ⟨(ω ^ 2 - ω₀ * ω₀) / (ω₁ * ω₁ - ω₀ * ω₀), div_nonneg (by nlinarith) hpos.le, ?_, ?_⟩
        · rw [div_le_one hpos]; nlinarith
        · have := div_mul_cancel₀ (ω ^ 2 - (ω₀ : ℝ) * ω₀) hpos.ne'
          linear_combination (-1 : ℝ) * this
    have hmean : (fun j => (1 - c) * sol ((ω₀ * ω₀ : ℚ) : ℝ) j + c * sol ((ω₁ * ω₁ : ℚ) : ℝ) j) =
        sol (ω ^ 2) := by
      have e : M.rhs r σ.loads (θ * 180 / π - 360 * z) (ω ^ 2) =
          (1 - c) • M.rhs r σ.loads (θ * 180 / π - 360 * z) ((ω₀ * ω₀ : ℚ) : ℝ) +
            c • M.rhs r σ.loads (θ * 180 / π - 360 * z) ((ω₁ * ω₁ : ℚ) : ℝ) := by
        funext i
        rw [hcω, rhs_mean]
        rfl
      simp only [sol, e, Matrix.mulVec_add, Matrix.mulVec_smul]
      rfl
    refine ⟨sol (ω ^ 2), balance_iff.2 (hsol _), fun u' hu' => ?_, fun l hl => ?_⟩
    · have h3 := balance_iff.1 hu'
      have h4 : (M.matrix r)⁻¹ *ᵥ (M.matrix r *ᵥ u') = sol (ω ^ 2) := by rw [h3]
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h4
    · refine holds_of hs1 hf (hv l hl) hω₁ (hm l hl) hω0 hω' ?_
      rw [← hmean]
      exact holdsForce_mean (he₀ _ (hsol _) l hl) (he₁ _ (hsol _) l hl) hc0 hc1

/-! ### Every angle lies in a piece -/

/-- A continuous motion with closed loops that starts in the tube of the first piece of a chain
stays in the thin tubes of its pieces: at every angle there is a piece that follows it. -/
theorem chain_near {S : System n} {Ls : List (Limit n)} {X : ℝ → Fin n → ℝ} :
    ∀ {qs : List (Piece n)} {p : Piece n} {k : ℕ}, Fits p k → chainOk S Ls p qs = true →
      ContinuousOn X (Icc (p.first k) (chainEnd k p qs)) →
      (∀ θ ∈ Icc (p.first k) (chainEnd k p qs), S.Closes θ (X θ)) →
      Tube.Near p.wR (p.centre (-(p.h : ℝ))) p.R (X (p.first k)) →
      ∀ θ ∈ Icc (p.first k) (chainEnd k p qs), ∃ e ∈ indexed k p qs,
        Fits e.2 e.1 ∧ e.2.Good S ∧ θ ∈ Icc (e.2.first e.1) (e.2.last e.1) ∧
          Tube.Near e.2.wR (e.2.centre (e.2.off e.1 θ)) (e.2.tight S) (X θ)
  | [], p, k, hk, h, hc, hcl, hn, θ, hθ => by
    simp only [chainOk] at h
    obtain ⟨Y, hY, hN⟩ := piece_moving S.real_nominal h hk
    simp only [Piece.ok, Bool.and_eq_true] at h
    have hg := Piece.good_of_tubeOk h.1
    have hle := first_le_last hg k
    have hend : chainEnd k p [] = p.last k := by simp [chainEnd, lastOf, halves]
    rw [hend] at hc hcl hθ
    have h0 := hN _ ⟨le_rfl, hle⟩
    have hw : ∀ i, 0 ≤ p.wR i := fun i => by simpa [Piece.wR] using (hg.w_pos i).le
    have e0 : X (p.first k) = Y (p.first k) := by
      refine piece_unique hg S.real_nominal hk ⟨le_rfl, hle⟩ (by rw [off_first]; exact hn)
        (fun i => (h0 i).trans (mul_le_mul_of_nonneg_right (Piece.tight_lt hg).le (hw i)))
        (hcl _ ⟨le_rfl, hle⟩) (hY.closes _ ⟨le_rfl, hle⟩)
    refine ⟨(k, p), by simp [indexed], hk, hg, hθ, ?_⟩
    rw [hY.unique X hc hcl e0 θ hθ]
    exact hN θ hθ
  | q :: qs, p, k, hk, h, hc, hcl, hn, θ, hθ => by
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, hm, hfit, hang, hnear⟩ := joins_spec hk h2
    obtain ⟨hle', -⟩ := chain_moving S.real_nominal hfit h3
    obtain ⟨Y, hY, hN⟩ := piece_moving S.real_nominal h1 hk
    simp only [Piece.ok, Bool.and_eq_true] at h1
    have hg := Piece.good_of_tubeOk h1.1
    have hle := first_le_last hg k
    have hend : chainEnd k p (q :: qs) = chainEnd (k + m) q qs := by
      simp only [chainEnd, lastOf, halves, ← hm, Nat.add_assoc]
    rw [hend] at hc hcl hθ
    rw [hang] at hle'
    have hw : ∀ i, 0 ≤ p.wR i := fun i => by simpa [Piece.wR] using (hg.w_pos i).le
    have sub1 : Icc (p.first k) (p.last k) ⊆ Icc (p.first k) (chainEnd (k + m) q qs) :=
      Icc_subset_Icc_right hle'
    have sub2 : Icc (p.last k) (chainEnd (k + m) q qs) ⊆
        Icc (p.first k) (chainEnd (k + m) q qs) := Icc_subset_Icc_left hle
    have h0 := hN _ ⟨le_rfl, hle⟩
    have e0 : X (p.first k) = Y (p.first k) := by
      refine piece_unique hg S.real_nominal hk ⟨le_rfl, hle⟩ (by rw [off_first]; exact hn)
        (fun i => (h0 i).trans (mul_le_mul_of_nonneg_right (Piece.tight_lt hg).le (hw i)))
        (hcl _ (sub1 ⟨le_rfl, hle⟩)) (hY.closes _ ⟨le_rfl, hle⟩)
    have hXY := hY.unique X (hc.mono sub1) (fun θ h => hcl θ (sub1 h)) e0
    rcases le_total θ (p.last k) with h' | h'
    · refine ⟨(k, p), by simp [indexed], hk, hg, ⟨hθ.1, h'⟩, ?_⟩
      rw [hXY θ ⟨hθ.1, h'⟩]
      exact hN θ ⟨hθ.1, h'⟩
    · have hstart : Tube.Near q.wR (q.centre (-(q.h : ℝ))) q.R (X (q.first (k + m))) := by
        rw [hang]
        refine hnear _ ?_
        rw [hXY _ ⟨hle, le_rfl⟩]
        have := hN _ ⟨hle, le_rfl⟩
        rwa [off_last] at this
      obtain ⟨e, he, hr⟩ := chain_near hfit h3 (by rw [hang]; exact hc.mono sub2)
        (by rw [hang]; exact fun θ h => hcl θ (sub2 h)) hstart θ (by rw [hang]; exact ⟨h', hθ.2⟩)
      refine ⟨e, ?_, hr⟩
      simp only [indexed, ← hm]
      exact List.mem_cons_of_mem _ he

end Linkage

end Englib
