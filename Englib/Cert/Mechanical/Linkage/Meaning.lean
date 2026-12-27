/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Linkage
public import Englib.Mechanical.Linkage
public import Englib.Core.Elementary.CosPi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A planar linkage over a whole turn: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main definitions

* `Cert.MechPoint.place`: where a point is, for an angle of the crank and a position of the joints.
* `Cert.LinkageLimit.Says`: what a limit means, as a distance, a position or an angle.

## Main statements

* `Cert.VerifiedLinkage.moves`: **one continuous motion of the joints over the whole range**, with
  closed loops, no singular position and every limit kept; it starts at the given position, and any
  continuous motion with the same start is this one.
* `Cert.VerifiedLinkage.repeats`: **over a full turn, the motion comes back to its start** and
  repeats for ever.
-/

@[expose] public section

open Real Set

namespace Englib.Cert

open Englib.Run Englib.Cert Linkage

variable {n : ℕ}

/-- Where a point of the mechanism is, at the crank angle `θ` and with the joints at `x`. -/
noncomputable def MechPoint.place (P : MechPoint n) (θ : ℝ) (x : Fin n → ℝ) : ℝ × ℝ :=
  (P.x.eval (cos θ) (sin θ) x, P.y.eval (cos θ) (sin θ) x)

/-- The length of a vector of the plane. -/
noncomputable def norm2 (v : ℝ × ℝ) : ℝ := sqrt (v.1 * v.1 + v.2 * v.2)

/-- The angle between two vectors of the plane, from 0 to `π`. -/
noncomputable def angle2 (v w : ℝ × ℝ) : ℝ :=
  arccos ((v.1 * w.1 + v.2 * w.2) / (norm2 v * norm2 w))

/-- **What a limit says** at the crank angle `θ`, with the joints at `x`: the distance of two
points, the position of a point along a direction, or the angle at `V` between the directions to `P`
and to `Q` (in degrees, times `π / 180`), lies between the bounds given. -/
def LinkageLimit.Says (θ : ℝ) (x : Fin n → ℝ) : LinkageLimit n → Prop
  | .distance P Q lo hi =>
    (∀ a ∈ lo, (a : ℝ) ≤ norm2 (P.place θ x - Q.place θ x)) ∧
      ∀ b ∈ hi, norm2 (P.place θ x - Q.place θ x) ≤ (b : ℝ)
  | .position P ux uy lo hi =>
    (∀ a ∈ lo, (a : ℝ) ≤ ux * (P.place θ x).1 + uy * (P.place θ x).2) ∧
      ∀ b ∈ hi, ux * (P.place θ x).1 + uy * (P.place θ x).2 ≤ (b : ℝ)
  | .angle P V Q _ _ lo hi =>
    (∀ a ∈ lo, π * (a / 180) ≤ angle2 (P.place θ x - V.place θ x) (Q.place θ x - V.place θ x)) ∧
      ∀ b ∈ hi, angle2 (P.place θ x - V.place θ x) (Q.place θ x - V.place θ x) ≤ π * (b / 180)

lemma eval_addMul (f g : Form n) (c : ℚ) (u v : ℝ) (x : Fin n → ℝ) :
    (f.addMul c g).eval u v x = f.eval u v x + c * g.eval u v x := by
  have : ∑ i, ((f.e i + c * g.e i : ℚ) : ℝ) * x i =
      ∑ i, (f.e i : ℝ) * x i + c * ∑ i, (g.e i : ℝ) * x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [Form.eval, Form.addMul, this]
  push_cast
  ring

lemma place_sub (P Q : MechPoint n) (θ : ℝ) (x : Fin n → ℝ) :
    (P.sub Q).place θ x = P.place θ x - Q.place θ x := by
  ext <;> simp [MechPoint.place, MechPoint.sub, eval_addMul] <;> ring

lemma value_dist (P Q : MechPoint n) (θ : ℝ) (x : Fin n → ℝ) :
    (distMeasure P Q).value (cos θ) (sin θ) x = norm2 (P.place θ x - Q.place θ x) ^ 2 := by
  rw [← place_sub, norm2, sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  rfl

lemma norm2_nonneg (v : ℝ × ℝ) : 0 ≤ norm2 v := sqrt_nonneg _

lemma norm2_neg (v w : ℝ × ℝ) : norm2 (v - w) = norm2 (w - v) := by
  simp only [norm2, Prod.fst_sub, Prod.snd_sub]
  congr 1
  ring

lemma sameForm_spec {f g : Form n} (h : sameForm f g = true) : f = g := by
  simp only [sameForm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  cases f; cases g
  simp only [Form.mk.injEq]
  exact ⟨h1, h2, h3, funext h4⟩

lemma samePoint_spec {P Q : MechPoint n} (h : samePoint P Q = true) : P = Q := by
  simp only [samePoint, Bool.and_eq_true] at h
  cases P; cases Q
  simp only [MechPoint.mk.injEq]
  exact ⟨sameForm_spec h.1, sameForm_spec h.2⟩

lemma isConst_spec {f : Form n} (h : isConst f = true) (u v : ℝ) (x : Fin n → ℝ) :
    f.eval u v x = f.a := by
  simp only [isConst, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  simp [Form.eval, h.1.1, h.1.2, h.2]

/-- `lengthOk`: the distance of the two points lies in the range `L`, whenever the loops close. -/
lemma lengthOk_spec {S : System n} {links : List (MechPoint n × MechPoint n × Fin n)}
    {P Q : MechPoint n} {L : ℚ × ℚ} (hL : 0 < L.1 ∧ L.1 ≤ L.2) (h : lengthOk S links P Q L = true)
    {v : ℝ → Fin n → ℝ} {θ : ℝ} (hv : S.Allows (v θ)) {x : Fin n → ℝ} (hx : S.ClosesAt v θ x) :
    (L.1 : ℝ) ≤ norm2 (P.place θ x - Q.place θ x) ∧
      norm2 (P.place θ x - Q.place θ x) ≤ L.2 := by
  have h1 : (0 : ℝ) < L.1 := by exact_mod_cast hL.1
  have h2 : (L.1 : ℝ) ≤ L.2 := by exact_mod_cast hL.2
  have fin : ∀ v : ℝ × ℝ, (L.1 : ℝ) ^ 2 ≤ norm2 v ^ 2 → norm2 v ^ 2 ≤ (L.2 : ℝ) ^ 2 →
      (L.1 : ℝ) ≤ norm2 v ∧ norm2 v ≤ L.2 := fun v a b =>
    ⟨(abs_le_of_sq_le_sq' a (norm2_nonneg _)).2,
      (abs_le_of_sq_le_sq' b (h1.le.trans h2)).2⟩
  simp only [lengthOk, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨⟨A, B, k⟩, -, h⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e : norm2 (P.place θ x - Q.place θ x) ^ 2 = (((P.sub Q).x.a * (P.sub Q).x.a +
        (P.sub Q).y.a * (P.sub Q).y.a : ℚ) : ℝ) := by
      rw [← value_dist]
      simp only [distMeasure, Measure.value, isConst_spec h1, isConst_spec h2]
      push_cast
      ring
    refine fin _ ?_ ?_ <;> rw [e]
    · exact_mod_cast h3.1
    · exact_mod_cast h3.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hr, hm⟩, hends⟩ := h
    have hk := hx k
    have hd : S.m k = distMeasure A B := by
      revert hm
      split
      · next X₁ Y₁ X₂ Y₂ he =>
        intro hm
        simp only [Bool.and_eq_true] at hm
        obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hm
        rw [he, sameForm_spec a, sameForm_spec b, sameForm_spec c, sameForm_spec d]
        rfl
      · simp
    rw [hd, value_dist] at hk
    have hAB : (L.1 : ℝ) ≤ norm2 (A.place θ x - B.place θ x) ∧
        norm2 (A.place θ x - B.place θ x) ≤ L.2 := by
      have r1 := Rat.cast_le (K := ℝ).2 hr.1
      have r2 := Rat.cast_le (K := ℝ).2 hr.2
      push_cast [Rat.abs_eq_abs] at r1 r2
      obtain ⟨a, b⟩ := abs_le.1 (hv k)
      refine fin _ ?_ ?_ <;> rw [hk] <;> linarith
    rcases hends with ⟨a, b⟩ | ⟨a, b⟩
    · rw [samePoint_spec a, samePoint_spec b]; exact hAB
    · rw [samePoint_spec a, samePoint_spec b, norm2_neg]; exact hAB

/-- `leastProduct` and `greatestProduct` bound the product with two lengths in their ranges. -/
lemma product_bounds {a b : ℚ × ℚ} (ha : 0 < a.1 ∧ a.1 ≤ a.2) (hb : 0 < b.1 ∧ b.1 ≤ b.2) (c : ℚ)
    {u v : ℝ} (hu : (a.1 : ℝ) ≤ u ∧ u ≤ a.2) (hv : (b.1 : ℝ) ≤ v ∧ v ≤ b.2) :
    ((leastProduct a b c : ℚ) : ℝ) ≤ u * v * c ∧ u * v * c ≤ (greatestProduct a b c : ℚ) := by
  have a1 : (0 : ℝ) < a.1 := by exact_mod_cast ha.1
  have b1 : (0 : ℝ) < b.1 := by exact_mod_cast hb.1
  have h1 : (a.1 : ℝ) * b.1 ≤ u * v := mul_le_mul hu.1 hv.1 b1.le (a1.le.trans hu.1)
  have h2 : u * v ≤ (a.2 : ℝ) * b.2 :=
    mul_le_mul hu.2 hv.2 (b1.le.trans hv.1) (a1.le.trans (hu.1.trans hu.2))
  unfold leastProduct greatestProduct
  split_ifs with h
  · have h' : (0 : ℝ) ≤ c := by exact_mod_cast h
    push_cast
    exact ⟨mul_le_mul_of_nonneg_right h1 h', mul_le_mul_of_nonneg_right h2 h'⟩
  · have h' : (c : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast
    exact ⟨mul_le_mul_of_nonpos_right h2 h', mul_le_mul_of_nonpos_right h1 h'⟩

/-- **A limit on a quantity means what it says**, for every mechanism within the tolerances. -/
theorem says_of_holds {S : System n} {links : List (MechPoint n × MechPoint n × Fin n)}
    {l : LinkageLimit n} (hl : l.ok S links = true) {v : ℝ → Fin n → ℝ} {θ : ℝ}
    (hv : S.Allows (v θ)) {x : Fin n → ℝ} (hx : S.ClosesAt v θ x)
    (h : l.limit.Holds θ x) : l.Says θ x := by
  cases l with
  | distance P Q lo hi =>
    simp only [LinkageLimit.ok, Bool.and_eq_true] at hl
    obtain ⟨⟨⟨-, hlo⟩, hhi⟩, -⟩ := hl
    simp only [LinkageLimit.limit, Limit.Holds, value_dist] at h
    constructor
    · intro a ha
      rw [Option.mem_def.1 ha] at hlo h
      have h1 := h.1 _ rfl
      push_cast at h1
      exact (abs_le_of_sq_le_sq' h1 (norm2_nonneg _)).2
    · intro b hb
      rw [Option.mem_def.1 hb] at hhi h
      have h0 : (0 : ℚ) ≤ b := by simpa using hhi
      have h1 := h.2 _ rfl
      push_cast at h1
      exact (abs_le_of_sq_le_sq' h1 (by exact_mod_cast h0)).2
  | position P ux uy lo hi =>
    have e : (LinkageLimit.position P ux uy lo hi).limit.m.value (cos θ) (sin θ) x =
        ux * (P.place θ x).1 + uy * (P.place θ x).2 := by
      simp only [LinkageLimit.limit, Measure.value, eval_addMul, MechPoint.place]
      simp [Form.eval]
    simp only [Limit.Holds, e] at h
    exact h
  | angle P V Q a b lo hi =>
    simp only [LinkageLimit.ok, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨⟨⟨-, ha, hb⟩, hlo⟩, hhi⟩, -⟩, hP⟩, hQ⟩ := hl
    have nP := lengthOk_spec ha hP hv hx
    have nQ := lengthOk_spec hb hQ hv hx
    have hab := mul_pos ((Rat.cast_pos (K := ℝ).2 ha.1).trans_le nP.1)
      ((Rat.cast_pos (K := ℝ).2 hb.1).trans_le nQ.1)
    have hprod := fun c => product_bounds ha hb c nP nQ
    set v' := P.place θ x - V.place θ x with hv'
    set w := Q.place θ x - V.place θ x with hw
    have e : (LinkageLimit.angle P V Q a b lo hi).limit.m.value (cos θ) (sin θ) x =
        v'.1 * w.1 + v'.2 * w.2 := by
      rw [hv', hw, ← place_sub, ← place_sub]; rfl
    simp only [Limit.Holds, e] at h
    have range : ∀ d : ℚ, 0 ≤ d → d ≤ 180 → 0 ≤ π * ((d : ℝ) / 180) ∧ π * ((d : ℝ) / 180) ≤ π := by
      intro d h0 h1
      have h0' : (0 : ℝ) ≤ d := by exact_mod_cast h0
      have h1' : (d : ℝ) ≤ 180 := by exact_mod_cast h1
      exact ⟨by positivity, by
        have := mul_le_mul_of_nonneg_left (by linarith : (d : ℝ) / 180 ≤ 1) pi_pos.le
        linarith⟩
    simp only [LinkageLimit.Says, angle2, ← hv', ← hw]
    constructor
    · intro d hd
      rw [Option.mem_def.1 hd] at hlo
      have h0 : 0 ≤ d ∧ d ≤ 180 := by simpa using hlo
      obtain ⟨r1, r2⟩ := range d h0.1 h0.2
      have h1 := h.2 (leastProduct a b (TrigBounds.cosPiLoQ (d / 180)))
        (by simp [LinkageLimit.limit, Option.mem_def.1 hd])
      have h1 := h1.trans (hprod _).1
      rw [TrigBounds.cosPiLoQ_eq] at h1
      have h2 := TrigBounds.cosPiLo_le (d / 180)
      push_cast at h1 h2
      have h3 : (v'.1 * w.1 + v'.2 * w.2) / (norm2 v' * norm2 w) ≤ cos (π * ((d : ℝ) / 180)) := by
        rw [div_le_iff₀ hab]
        linarith [mul_le_mul_of_nonneg_left h2 hab.le]
      rw [← arccos_cos r1 r2]
      exact arccos_le_arccos h3
    · intro d hd
      rw [Option.mem_def.1 hd] at hhi
      have h0 : 0 ≤ d ∧ d ≤ 180 := by simpa using hhi
      obtain ⟨r1, r2⟩ := range d h0.1 h0.2
      have h1 := h.1 (greatestProduct a b (TrigBounds.cosPiHiQ (d / 180)))
        (by simp [LinkageLimit.limit, Option.mem_def.1 hd])
      have h1 := (hprod _).2.trans h1
      rw [TrigBounds.cosPiHiQ_eq] at h1
      have h2 := TrigBounds.le_cosPiHi (d / 180)
      push_cast at h1 h2
      have h3 : cos (π * ((d : ℝ) / 180)) ≤
          (v'.1 * w.1 + v'.2 * w.2) / (norm2 v' * norm2 w) := by
        rw [le_div_iff₀ hab]
        linarith [mul_le_mul_of_nonneg_left h2 hab.le]
      rw [← arccos_cos r1 r2]
      exact arccos_le_arccos h3

/-! ### The angles -/

lemma angleBefore_spec {k : ℕ} {t d : ℚ} (h : angleBefore k t d = true) :
    angle k t ≤ d * π / 180 := by
  have hp := pi_pos
  have key : arctan t ≤ (((d - 180 * k) / 360 : ℚ) : ℝ) * π → angle k t ≤ d * π / 180 := by
    intro h; push_cast at h; simp only [angle]; linarith
  simp only [angleBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine key ?_
  set v := (d - 180 * k) / 360
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
  · have : (0 : ℝ) ≤ v := by exact_mod_cast h2
    rw [h1, Rat.cast_zero, arctan_zero]
    positivity
  · have : ((-1 / 4 : ℚ) : ℝ) ≤ v := by exact_mod_cast h2
    push_cast at this
    rw [h1, Rat.cast_neg, Rat.cast_one, arctan_neg, arctan_one]
    nlinarith
  · have h1 := TrigBounds.le_atanHi t
    rw [TrigBounds.atanHiQ_eq] at h
    have h2 := Rat.cast_le (K := ℝ).2 h
    refine h1.trans (h2.trans ?_)
    split_ifs with h0
    · have h0' : (0 : ℝ) ≤ v := by exact_mod_cast h0
      push_cast
      exact mul_le_mul_of_nonneg_left TrigBounds.piLo_lt.le h0'
    · have h0' : (v : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h0).le
      push_cast
      exact mul_le_mul_of_nonpos_left TrigBounds.lt_piHi.le h0'

lemma angleAfter_spec {k : ℕ} {t d : ℚ} (h : angleAfter k t d = true) :
    d * π / 180 ≤ angle k t := by
  have hp := pi_pos
  have key : (((d - 180 * k) / 360 : ℚ) : ℝ) * π ≤ arctan t → d * π / 180 ≤ angle k t := by
    intro h; push_cast at h; simp only [angle]; linarith
  simp only [angleAfter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine key ?_
  set v := (d - 180 * k) / 360
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
  · have : (v : ℝ) ≤ 0 := by exact_mod_cast h2
    rw [h1, Rat.cast_zero, arctan_zero]
    exact mul_nonpos_of_nonpos_of_nonneg this hp.le
  · have : (v : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    rw [h1, Rat.cast_one, arctan_one]
    nlinarith
  · have h1 := TrigBounds.atanLo_le t
    rw [TrigBounds.atanLoQ_eq] at h
    have h2 := Rat.cast_le (K := ℝ).2 h
    refine le_trans ?_ (h2.trans h1)
    split_ifs with h0
    · have h0' : (0 : ℝ) ≤ v := by exact_mod_cast h0
      push_cast
      exact mul_le_mul_of_nonneg_left TrigBounds.lt_piHi.le h0'
    · have h0' : (v : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h0).le
      push_cast
      exact mul_le_mul_of_nonpos_left TrigBounds.piLo_lt.le h0'

/-! ### The motion -/

namespace VerifiedLinkage

variable (V : VerifiedLinkage)

/-- **What holds at every angle**, for the mechanism whose equations have the values `v`: the loops
close, the position is not singular, and every limit says true. -/
def GoodAt (v : ℝ → Fin V.n → ℝ) (θ : ℝ) (x : Fin V.n → ℝ) : Prop :=
  V.S.ClosesAt v θ x ∧ (V.S.jac θ x).det ≠ 0 ∧ ∀ l ∈ V.limits, l.Says θ x

/-- What holds at every angle, for the nominal mechanism. -/
abbrev Good (θ : ℝ) (x : Fin V.n → ℝ) : Prop := V.GoodAt (fun _ => V.S.vR) θ x

lemma good_of {v : ℝ → Fin V.n → ℝ} (hv : V.S.Real v) {θ : ℝ} {x : Fin V.n → ℝ}
    (h1 : V.S.ClosesAt v θ x) (h2 : (V.S.jac θ x).det ≠ 0)
    (h3 : ∀ l ∈ V.limits.map LinkageLimit.limit, l.Holds θ x) : V.GoodAt v θ x :=
  ⟨h1, h2, fun l hl => says_of_holds (V.hLimits l hl) (hv.allows θ) h1
    (h3 _ (List.mem_map_of_mem hl))⟩

/-- The size with a number (0 if there is none). -/
def sizeOf (ℓ : Fin V.n → ℝ) (o : ℕ) : ℝ := if h : o < V.n then ℓ ⟨o, h⟩ else 0

/-- **The values of the equations for a mechanism with the true sizes `ℓ`**, at the angle `θ`: a
length enters by its square; a pin of the crank that lies farther out by `ρ` is off by `ρ` times the
direction of `(u, v)` turned by `θ`. -/
noncomputable def valuesOf (ℓ : Fin V.n → ℝ) (θ : ℝ) (k : Fin V.n) : ℝ :=
  match (V.sizes k).kind with
  | .length => ℓ k ^ 2
  | .place => ℓ k
  | .pin false o u v => V.sizeOf ℓ o * ((u * cos θ - v * sin θ) / sqrt (u ^ 2 + v ^ 2))
  | .pin true o u v => V.sizeOf ℓ o * ((v * cos θ + u * sin θ) / sqrt (u ^ 2 + v ^ 2))

/-- The true sizes `ℓ` (lengths of the links, coordinates of the pivots, places of the guides, how
much farther out the pins of the crank are) are within the tolerances. -/
def Within (ℓ : Fin V.n → ℝ) : Prop := ∀ k, |ℓ k - (V.sizes k).nominal| ≤ (V.sizes k).tol

/-- A component of a direction is at most 1. -/
lemma abs_direction_le {p q u v : ℝ} (h : p ^ 2 + q ^ 2 = u ^ 2 + v ^ 2) :
    |p / sqrt (u ^ 2 + v ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
  refine div_le_one_of_le₀ (abs_le_sqrt ?_) (sqrt_nonneg _)
  nlinarith [sq_nonneg q]

lemma real_of_within {ℓ : Fin V.n → ℝ} (h : V.Within ℓ) : V.S.Real (V.valuesOf ℓ) := by
  refine ⟨fun θ k => ?_, continuous_pi fun k => ?_, fun θ => funext fun k => ?_⟩
  · obtain ⟨h1, h2⟩ := V.hSizes k
    have hk := h k
    have hp := V.hPins
    simp only [pinsOk, List.all_eq_true, List.mem_finRange, forall_const] at hp
    have hpk := hp k
    rw [h1, h2, valuesOf, MechSize.value, MechSize.slack]
    cases hkind : (V.sizes k).kind with
    | length =>
      refine le_trans ?_ (le_abs_self _)
      push_cast [Rat.abs_eq_abs]
      have e : ℓ k ^ 2 - (V.sizes k).nominal ^ 2 =
          2 * (V.sizes k).nominal * (ℓ k - (V.sizes k).nominal) +
            (ℓ k - (V.sizes k).nominal) ^ 2 := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left hk (by positivity)
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    | place => exact hk.trans (le_abs_self _)
    | pin second o u v =>
      simp only [hkind, Bool.and_eq_true] at hpk
      have ho : |V.sizeOf ℓ o| ≤ (V.sizes k).tol := by
        have h3 := hpk.2
        split_ifs at h3 with hn
        have h4 := of_decide_eq_true h3
        have h5 := h ⟨o, hn⟩
        rw [h4.1, h4.2, Rat.cast_zero, sub_zero] at h5
        simpa only [sizeOf, hn, ↓reduceDIte] using h5
      have fin : ∀ {t : ℝ}, |t| ≤ 1 → |V.sizeOf ℓ o * t - ((0 : ℚ) : ℝ)| ≤
          |((V.sizes k).tol : ℝ)| := fun ht => by
        rw [Rat.cast_zero, sub_zero, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans (ho.trans (le_abs_self _))
      have h6 := sin_sq_add_cos_sq θ
      cases second with
      | false =>
        exact fin (abs_direction_le (q := v * cos θ + u * sin θ)
          (by linear_combination ((u : ℝ) ^ 2 + v ^ 2) * h6))
      | true =>
        exact fin (abs_direction_le (q := u * cos θ - v * sin θ)
          (by linear_combination ((u : ℝ) ^ 2 + v ^ 2) * h6))
  · simp only [valuesOf]
    split <;> fun_prop
  · simp only [valuesOf, cos_add_two_pi, sin_add_two_pi]

lemma start_near {x : Fin V.n → ℝ}
    (h : Tube.Near V.p.wR (V.p.centre (-(V.p.h : ℝ))) (V.p.tight V.S) x) (i : Fin V.n) :
    |x i - V.start i| ≤ V.within := by
  have h0 := V.hStart
  simp only [startOk, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at h0
  have h1 := Rat.cast_le (K := ℝ).2 (h0 i)
  simp only [Rat.abs_eq_abs] at h1
  push_cast at h1
  rw [← evalR_cast] at h1
  push_cast at h1
  have h2 := h i
  have e : x i - V.start i = (x i - V.p.centre (-(V.p.h : ℝ)) i) +
      (evalR (-(V.p.h : ℝ)) (V.p.x i) - V.start i) := by
    simp only [Piece.centre]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  simp only [Piece.wR] at h2
  linarith

lemma range_facts : Fits V.p V.k ∧ V.p.first V.k ≤ V.from_ * π / 180 ∧
    (V.from_ - startSlack) * π / 180 ≤ V.p.first V.k := by
  have h := V.hRange
  simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  have a := angleBefore_spec h2
  have b := angleAfter_spec h3
  push_cast at a b
  exact ⟨h1, a, b⟩

/-- `moves` for the values `v` of the equations. -/
theorem moves_of {v : ℝ → Fin V.n → ℝ} (hv : V.S.Real v) (hf : V.to ≠ V.from_ + 360) :
    ∃ (α β : ℝ) (X : ℝ → Fin V.n → ℝ),
    (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧ V.to * π / 180 ≤ β ∧
      ContinuousOn X (Icc α β) ∧ (∀ θ ∈ Icc α β, V.GoodAt v θ (X θ)) ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, ContinuousOn Z (Icc α β) →
        (∀ θ ∈ Icc α β, V.S.ClosesAt v θ (Z θ)) → Z α = X α → ∀ θ ∈ Icc α β, Z θ = X θ := by
  obtain ⟨hk, h1, h2⟩ := V.range_facts
  obtain ⟨-, -, X, hX, hs, -⟩ := chain_moving hv hk V.hChain
  have h := V.hRange
  simp only [rangeOk, Bool.and_eq_true, hf, ↓reduceIte] at h
  have h3 := angleAfter_spec h.2
  push_cast at h3
  exact ⟨_, _, X, h2, h1, h3, hX.cont, fun θ hθ => V.good_of hv (hX.closes θ hθ)
    (hX.regular θ hθ) (hX.limits θ hθ), V.start_near hs, hX.unique⟩

/-- **One continuous motion over the whole range** (when the range is not a full turn). There are an
angle `α`, at most one degree before the first angle, an angle `β` not before the last one, and a
motion `X` of the joints between them, such that: the joints move continuously; at every angle the
loops close, the position is not singular, and every limit holds; the motion starts within `within`
of the given position; and any continuous motion with closed loops and the same start is this one.
This is the nominal mechanism; `moves_within` speaks of all those within the tolerances. -/
theorem moves (hf : V.to ≠ V.from_ + 360) : ∃ (α β : ℝ) (X : ℝ → Fin V.n → ℝ),
    (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧ V.to * π / 180 ≤ β ∧
      ContinuousOn X (Icc α β) ∧ (∀ θ ∈ Icc α β, V.Good θ (X θ)) ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, ContinuousOn Z (Icc α β) → (∀ θ ∈ Icc α β, V.S.Closes θ (Z θ)) →
        Z α = X α → ∀ θ ∈ Icc α β, Z θ = X θ :=
  V.moves_of V.S.real_nominal hf

/-- **The same for every mechanism within the tolerances**: whatever the true sizes `ℓ`, each within
its tolerance and constant in time, the mechanism with these sizes moves over the whole range,
without a singular position and within every limit. -/
theorem moves_within {ℓ : Fin V.n → ℝ} (h : V.Within ℓ) (hf : V.to ≠ V.from_ + 360) :
    ∃ (α β : ℝ) (X : ℝ → Fin V.n → ℝ),
    (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧ V.to * π / 180 ≤ β ∧
      ContinuousOn X (Icc α β) ∧ (∀ θ ∈ Icc α β, V.GoodAt (V.valuesOf ℓ) θ (X θ)) ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, ContinuousOn Z (Icc α β) →
        (∀ θ ∈ Icc α β, V.S.ClosesAt (V.valuesOf ℓ) θ (Z θ)) →
        Z α = X α → ∀ θ ∈ Icc α β, Z θ = X θ :=
  V.moves_of (V.real_of_within h) hf

/-- `repeats` for the values `v` of the equations. -/
theorem repeats_of {v : ℝ → Fin V.n → ℝ} (hv : V.S.Real v) (hf : V.to = V.from_ + 360) :
    ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧
    (∀ θ, X (θ + 2 * π) = X θ) ∧ (∀ θ, V.GoodAt v θ (X θ)) ∧
    ∃ α : ℝ, (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, Continuous Z → (∀ θ, V.S.ClosesAt v θ (Z θ)) → Z α = X α →
        ∀ θ, α ≤ θ → Z θ = X θ := by
  obtain ⟨hk, h1, h2⟩ := V.range_facts
  have h := V.hRange
  simp only [rangeOk, Bool.and_eq_true, hf, ↓reduceIte, decide_eq_true_eq] at h
  obtain ⟨X, hc, hper, hg, hs, hu⟩ := exists_periodic hv hk V.hChain h.2.1 h.2.2
  exact ⟨X, hc, hper, fun θ => V.good_of hv (hg θ).1 (hg θ).2.1 (hg θ).2.2, _, h2, h1,
    V.start_near hs, hu⟩

/-- **Over a full turn, the motion comes back to its start and repeats for ever.** There is a motion
`X` of the joints for all angles of the crank, continuous, with period `2π`, such that at every
angle the loops close, the position is not singular, and every limit holds. At an angle `α`, at most
one degree before the first angle, it is within `within` of the given position, and any continuous
motion with closed loops that is there at `α` is this one from then on. This is the nominal
mechanism; `repeats_within` speaks of all those within the tolerances. -/
theorem repeats (hf : V.to = V.from_ + 360) : ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧
    (∀ θ, X (θ + 2 * π) = X θ) ∧ (∀ θ, V.Good θ (X θ)) ∧
    ∃ α : ℝ, (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, Continuous Z → (∀ θ, V.S.Closes θ (Z θ)) → Z α = X α →
        ∀ θ, α ≤ θ → Z θ = X θ :=
  V.repeats_of V.S.real_nominal hf

/-- **Every mechanism within the tolerances turns all around**: whatever the true sizes `ℓ`, each
within its tolerance and constant in time, the mechanism with these sizes has a motion as in
`repeats`, without a singular position and within every limit. -/
theorem repeats_within {ℓ : Fin V.n → ℝ} (h : V.Within ℓ) (hf : V.to = V.from_ + 360) :
    ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧
    (∀ θ, X (θ + 2 * π) = X θ) ∧ (∀ θ, V.GoodAt (V.valuesOf ℓ) θ (X θ)) ∧
    ∃ α : ℝ, (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, Continuous Z →
        (∀ θ, V.S.ClosesAt (V.valuesOf ℓ) θ (Z θ)) → Z α = X α → ∀ θ, α ≤ θ → Z θ = X θ :=
  V.repeats_of (V.real_of_within h) hf

end VerifiedLinkage

end Englib.Cert
