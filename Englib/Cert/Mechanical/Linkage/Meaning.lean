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

/-- `lengthOk`: the distance of the two points is `L`, whenever the loops close. -/
lemma lengthOk_spec {S : System n} {links : List (MechPoint n × MechPoint n × Fin n)}
    {P Q : MechPoint n} {L : ℚ} (hL : 0 < L) (h : lengthOk S links P Q L = true) {θ : ℝ}
    {x : Fin n → ℝ} (hx : S.Closes θ x) : norm2 (P.place θ x - Q.place θ x) = L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have fin : ∀ v : ℝ × ℝ, norm2 v ^ 2 = (L : ℝ) ^ 2 → norm2 v = L := fun v hv =>
    (pow_left_inj₀ (norm2_nonneg v) hL'.le two_ne_zero).1 hv
  simp only [lengthOk, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨⟨A, B, k⟩, -, h⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine fin _ ?_
    rw [← value_dist]
    simp only [distMeasure, Measure.value, isConst_spec h1, isConst_spec h2]
    exact_mod_cast h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hv, hm⟩, hends⟩ := h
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
    rw [hd, value_dist, hv] at hk
    push_cast at hk
    have hAB := fin _ hk
    rcases hends with ⟨a, b⟩ | ⟨a, b⟩
    · rw [samePoint_spec a, samePoint_spec b]; exact hAB
    · rw [samePoint_spec a, samePoint_spec b, norm2_neg]; exact hAB

/-- **A limit on a quantity means what it says.** -/
theorem says_of_holds {S : System n} {links : List (MechPoint n × MechPoint n × Fin n)}
    {l : LinkageLimit n} (hl : l.ok S links = true) {θ : ℝ} {x : Fin n → ℝ}
    (hx : S.Closes θ x) (h : l.limit.Holds θ x) : l.Says θ x := by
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
    have nP := lengthOk_spec ha hP hx
    have nQ := lengthOk_spec hb hQ hx
    have hab : (0 : ℝ) < a * b := by exact_mod_cast mul_pos ha hb
    set v := P.place θ x - V.place θ x with hv
    set w := Q.place θ x - V.place θ x with hw
    have e : (LinkageLimit.angle P V Q a b lo hi).limit.m.value (cos θ) (sin θ) x =
        v.1 * w.1 + v.2 * w.2 := by
      rw [hv, hw, ← place_sub, ← place_sub]; rfl
    simp only [Limit.Holds, e] at h
    have range : ∀ d : ℚ, 0 ≤ d → d ≤ 180 → 0 ≤ π * ((d : ℝ) / 180) ∧ π * ((d : ℝ) / 180) ≤ π := by
      intro d h0 h1
      have h0' : (0 : ℝ) ≤ d := by exact_mod_cast h0
      have h1' : (d : ℝ) ≤ 180 := by exact_mod_cast h1
      exact ⟨by positivity, by
        have := mul_le_mul_of_nonneg_left (by linarith : (d : ℝ) / 180 ≤ 1) pi_pos.le
        linarith⟩
    simp only [LinkageLimit.Says, angle2, ← hv, ← hw, nP, nQ]
    constructor
    · intro d hd
      rw [Option.mem_def.1 hd] at hlo
      have h0 : 0 ≤ d ∧ d ≤ 180 := by simpa using hlo
      obtain ⟨r1, r2⟩ := range d h0.1 h0.2
      have h1 := h.2 (a * b * TrigBounds.cosPiLoQ (d / 180))
        (by simp [LinkageLimit.limit, Option.mem_def.1 hd])
      rw [TrigBounds.cosPiLoQ_eq] at h1
      have h2 := TrigBounds.cosPiLo_le (d / 180)
      push_cast at h1 h2
      have h3 : (v.1 * w.1 + v.2 * w.2) / (a * b) ≤ cos (π * ((d : ℝ) / 180)) := by
        rw [div_le_iff₀ hab]
        nlinarith [mul_le_mul_of_nonneg_left h2 hab.le]
      rw [← arccos_cos r1 r2]
      exact arccos_le_arccos h3
    · intro d hd
      rw [Option.mem_def.1 hd] at hhi
      have h0 : 0 ≤ d ∧ d ≤ 180 := by simpa using hhi
      obtain ⟨r1, r2⟩ := range d h0.1 h0.2
      have h1 := h.1 (a * b * TrigBounds.cosPiHiQ (d / 180))
        (by simp [LinkageLimit.limit, Option.mem_def.1 hd])
      rw [TrigBounds.cosPiHiQ_eq] at h1
      have h2 := TrigBounds.le_cosPiHi (d / 180)
      push_cast at h1 h2
      have h3 : cos (π * ((d : ℝ) / 180)) ≤ (v.1 * w.1 + v.2 * w.2) / (a * b) := by
        rw [le_div_iff₀ hab]
        nlinarith [mul_le_mul_of_nonneg_left h2 hab.le]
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

/-- **What holds at every angle**: the loops close, the position is not singular, and every limit
says true. -/
def Good (θ : ℝ) (x : Fin V.n → ℝ) : Prop :=
  V.S.Closes θ x ∧ (V.S.jac θ x).det ≠ 0 ∧ ∀ l ∈ V.limits, l.Says θ x

lemma good_of {θ : ℝ} {x : Fin V.n → ℝ} (h1 : V.S.Closes θ x) (h2 : (V.S.jac θ x).det ≠ 0)
    (h3 : ∀ l ∈ V.limits.map LinkageLimit.limit, l.Holds θ x) : V.Good θ x :=
  ⟨h1, h2, fun l hl => says_of_holds (V.hLimits l hl) h1 (h3 _ (List.mem_map_of_mem hl))⟩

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

/-- **One continuous motion over the whole range** (when the range is not a full turn). There are an
angle `α`, at most one degree before the first angle, an angle `β` not before the last one, and a
motion `X` of the joints between them, such that: the joints move continuously; at every angle the
loops close, the position is not singular, and every limit holds; the motion starts within `within`
of the given position; and any continuous motion with closed loops and the same start is this one.
-/
theorem moves (hf : V.to ≠ V.from_ + 360) : ∃ (α β : ℝ) (X : ℝ → Fin V.n → ℝ),
    (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧ V.to * π / 180 ≤ β ∧
      ContinuousOn X (Icc α β) ∧ (∀ θ ∈ Icc α β, V.Good θ (X θ)) ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, ContinuousOn Z (Icc α β) → (∀ θ ∈ Icc α β, V.S.Closes θ (Z θ)) →
        Z α = X α → ∀ θ ∈ Icc α β, Z θ = X θ := by
  obtain ⟨hk, h1, h2⟩ := V.range_facts
  obtain ⟨-, -, X, hX, hs, -⟩ := chain_moving hk V.hChain
  have h := V.hRange
  simp only [rangeOk, Bool.and_eq_true, hf, ↓reduceIte] at h
  have h3 := angleAfter_spec h.2
  push_cast at h3
  exact ⟨_, _, X, h2, h1, h3, hX.cont, fun θ hθ => V.good_of (hX.closes θ hθ) (hX.regular θ hθ)
    (hX.limits θ hθ), V.start_near hs, hX.unique⟩

/-- **Over a full turn, the motion comes back to its start and repeats for ever.** There is a motion
`X` of the joints for all angles of the crank, continuous, with period `2π`, such that at every
angle the loops close, the position is not singular, and every limit holds. At an angle `α`, at most
one degree before the first angle, it is within `within` of the given position, and any continuous
motion with closed loops that is there at `α` is this one from then on. -/
theorem repeats (hf : V.to = V.from_ + 360) : ∃ X : ℝ → Fin V.n → ℝ, Continuous X ∧
    (∀ θ, X (θ + 2 * π) = X θ) ∧ (∀ θ, V.Good θ (X θ)) ∧
    ∃ α : ℝ, (V.from_ - startSlack) * π / 180 ≤ α ∧ α ≤ V.from_ * π / 180 ∧
      (∀ i, |X α i - V.start i| ≤ V.within) ∧
      ∀ Z : ℝ → Fin V.n → ℝ, Continuous Z → (∀ θ, V.S.Closes θ (Z θ)) → Z α = X α →
        ∀ θ, α ≤ θ → Z θ = X θ := by
  obtain ⟨hk, h1, h2⟩ := V.range_facts
  have h := V.hRange
  simp only [rangeOk, Bool.and_eq_true, hf, ↓reduceIte, decide_eq_true_eq] at h
  obtain ⟨X, hc, hper, hg, hs, hu⟩ := exists_periodic hk V.hChain h.2.1 h.2.2
  exact ⟨X, hc, hper, fun θ => V.good_of (hg θ).1 (hg θ).2.1 (hg θ).2.2, _, h2, h1,
    V.start_near hs, hu⟩

end VerifiedLinkage

end Englib.Cert
