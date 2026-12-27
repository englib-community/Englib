/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Strength.StressField.Principal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.FieldSimp

/-!
# Strength criteria over the reals, convex, for every combination of load cases

The criteria of `StressField.Crit` stated over the reals, and the integer tests of one state and of
every combination proved to decide them.

## Main definitions

* `StressField.Crit.Holds`: von Mises, Tresca, greatest and least principal stress, or
  Drucker–Prager, stated over the reals.
* `StressField.combo`: a state plus each load case times its factor.

## Main statements

* `StressField.Crit.holds_mix`: **the admissible stresses form a convex set**, for each criterion:
  between two admissible states every state is admissible. So the ends of the factors' ranges
  decide.
* `StressField.Crit.ok_iff`: the integer test of one state decides the criterion.
* `StressField.quick_sound`: the quick test with intervals is enough.
* `StressField.boxOk_iff`: **the test of a point decides the criterion for every combination**.

## References

* Tresca, von Mises and Drucker–Prager criteria, freely readable: P. Kelly, *Solid Mechanics
  Part II*, University of Auckland, section 8.3 (Drucker–Prager: equation 8.3.30),
  <https://pkel015.connect.amazon.auckland.ac.nz/SolidMechanicsBooks/Part_II/index.html>

## Tags

von Mises, Tresca, Drucker-Prager, principal stress, load combination, convex

## Summary

- Contents: strength criteria for stresses in three dimensions
- Results: **convex, so the ends of the load factors' ranges decide**; exact tests, both ways

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace StressField

/-! ### The criteria over the reals -/

namespace Stress

/-- The von Mises stress. -/
noncomputable def vonMises (s : Stress ℝ) : ℝ := √s.misesSq

/-- `I₁`: the sum of the normal stresses, three times the mean stress (positive in tension). -/
def trace (s : Stress ℝ) : ℝ := s.xx + s.yy + s.zz

/-- `√J₂`, with `J₂` the second invariant of the deviatoric stress: the von Mises stress over
`√3`. -/
noncomputable def sqrtJ2 (s : Stress ℝ) : ℝ := √(s.misesSq / 3)

/-- Every component multiplied by `a`. -/
def scale (a : ℝ) (s : Stress ℝ) : Stress ℝ := s.map (a * ·)

/-- The state at the share `a` of the way from `t` to `s`. -/
def mix (a : ℝ) (s t : Stress ℝ) : Stress ℝ := (s.scale a).addMul (1 - a) t

/-- An integer state as a real one. -/
def toReal (s : Stress ℤ) : Stress ℝ := s.map (Int.cast ·)

end Stress

/-- **The criterion**, over the reals, at the multiplier `m` of its limits (see `Crit`). The Tresca
stress is twice the greatest shear stress over all pairs of orthogonal directions, that is, the
difference of the greatest and the least principal stress; the principal stresses are the greatest
and the least normal stress over all planes. -/
def Crit.Holds (c : Crit ℝ) (m : ℝ) (s : Stress ℝ) : Prop :=
  match c with
  | .mises l => s.vonMises ≤ m * l
  | .tresca l => ∀ n t, IsUnit3 n → IsUnit3 t → n ⬝ᵥ t = 0 → 2 * |s.onPlane n t| ≤ m * l
  | .principal t c => (∀ T ∈ t, ∀ n, IsUnit3 n → s.onPlane n n ≤ m * T) ∧
      ∀ C ∈ c, ∀ n, IsUnit3 n → -(m * C) ≤ s.onPlane n n
  | .druckerPrager p q l => p * s.trace + q * s.sqrtJ2 ≤ m * l

namespace Stress

/-- The deviatoric part of a stress as a vector whose length is the von Mises stress. -/
noncomputable def dev (s : Stress ℝ) : EuclideanSpace ℝ (Fin 6) :=
  !₂[(s.xx - s.yy) / √2, (s.yy - s.zz) / √2, (s.zz - s.xx) / √2,
    √3 * s.xy, √3 * s.yz, √3 * s.xz]

theorem vonMises_eq_norm (s : Stress ℝ) : s.vonMises = ‖s.dev‖ := by
  rw [vonMises, EuclideanSpace.norm_eq]
  congr 1
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [dev, Fin.sum_univ_six, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, h2, h3,
    Matrix.cons_val]
  unfold misesSq
  ring

theorem dev_mix (a : ℝ) (s t : Stress ℝ) : (mix a s t).dev = a • s.dev + (1 - a) • t.dev := by
  ext i
  fin_cases i <;> simp [dev, mix, scale, addMul, map] <;> ring

/-- The von Mises stress is convex. -/
theorem vonMises_mix_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (s t : Stress ℝ) :
    (mix a s t).vonMises ≤ a * s.vonMises + (1 - a) * t.vonMises := by
  rw [vonMises_eq_norm, vonMises_eq_norm, vonMises_eq_norm, dev_mix]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.mpr h1)]

theorem sqrtJ2_eq (s : Stress ℝ) : s.sqrtJ2 = s.vonMises / √3 := by
  rw [sqrtJ2, vonMises, Real.sqrt_div' _ (by norm_num)]

theorem onPlane_mix (a : ℝ) (s t : Stress ℝ) (n m : Fin 3 → ℝ) :
    (mix a s t).onPlane n m = a * s.onPlane n m + (1 - a) * t.onPlane n m := by
  simp only [onPlane_eq, mix, scale, addMul, map]
  ring

theorem trace_mix (a : ℝ) (s t : Stress ℝ) :
    (mix a s t).trace = a * s.trace + (1 - a) * t.trace := by
  simp only [trace, mix, scale, addMul, map]
  ring

theorem onPlane_scale (a : ℝ) (s : Stress ℝ) (n m : Fin 3 → ℝ) :
    (s.scale a).onPlane n m = a * s.onPlane n m := by
  simp only [onPlane_eq, scale, map]
  ring

theorem misesSq_scale (a : ℝ) (s : Stress ℝ) : (s.scale a).misesSq = a ^ 2 * s.misesSq := by
  simp only [misesSq, scale, map]
  ring

theorem vonMises_scale {a : ℝ} (ha : 0 ≤ a) (s : Stress ℝ) :
    (s.scale a).vonMises = a * s.vonMises := by
  rw [vonMises, misesSq_scale, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha, vonMises]

theorem sqrtJ2_scale {a : ℝ} (ha : 0 ≤ a) (s : Stress ℝ) :
    (s.scale a).sqrtJ2 = a * s.sqrtJ2 := by
  rw [sqrtJ2_eq, sqrtJ2_eq, vonMises_scale ha, mul_div_assoc]

theorem trace_scale (a : ℝ) (s : Stress ℝ) : (s.scale a).trace = a * s.trace := by
  simp only [trace, scale, map]
  ring

/-- The von Mises stress of a plane state is the one of the plane formula. -/
theorem misesSq_plane (x y t : ℝ) :
    misesSq ⟨x, y, 0, t, 0, 0⟩ = x ^ 2 - x * y + y ^ 2 + 3 * t ^ 2 := by
  simp only [misesSq]
  ring

end Stress

/-- The mean of two numbers that are at most `x`, with weights that are not negative and add up
to 1, is at most `x`. -/
theorem mix_le {a u v x : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hu : u ≤ x) (hv : v ≤ x) :
    a * u + (1 - a) * v ≤ x := by
  nlinarith [mul_le_mul_of_nonneg_left hu h0, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h1)]

/-- For Drucker–Prager, the weight of `√J₂` is not negative; nothing for the others. -/
def Crit.PosWeight {α : Type*} [Zero α] [LE α] : Crit α → Prop
  | .druckerPrager _ q _ => 0 ≤ q
  | _ => True

/-- **The admissible stresses form a convex set**: if two states meet the criterion, so does every
state between them. This is why the ends of the ranges of the load factors are enough. -/
theorem Crit.holds_mix {c : Crit ℝ} (hc : c.PosWeight) {m a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1)
    {s t : Stress ℝ} (hs : c.Holds m s) (ht : c.Holds m t) : c.Holds m (Stress.mix a s t) := by
  cases c with
  | mises l => exact (Stress.vonMises_mix_le h0 h1 s t).trans (mix_le h0 h1 hs ht)
  | tresca l =>
    intro n r hn hr hnr
    have a1 := hs n r hn hr hnr
    have a2 := ht n r hn hr hnr
    rw [Stress.onPlane_mix]
    have := abs_add_le (a * s.onPlane n r) ((1 - a) * t.onPlane n r)
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)] at this
    have := mix_le h0 h1 a1 a2
    linarith
  | principal T C =>
    refine ⟨fun x hx n hn => ?_, fun x hx n hn => ?_⟩
    · rw [Stress.onPlane_mix]
      exact mix_le h0 h1 (hs.1 x hx n hn) (ht.1 x hx n hn)
    · rw [Stress.onPlane_mix]
      have := mix_le h0 h1 (neg_le.mp (hs.2 x hx n hn)) (neg_le.mp (ht.2 x hx n hn))
      linarith
  | druckerPrager p q l =>
    have hq : 0 ≤ q := hc
    have hs : p * s.trace + q * s.sqrtJ2 ≤ m * l := hs
    have ht : p * t.trace + q * t.sqrtJ2 ≤ m * l := ht
    change p * _ + q * _ ≤ m * l
    have h3 : 0 < √(3 : ℝ) := by positivity
    have := div_le_div_of_nonneg_right (Stress.vonMises_mix_le h0 h1 s t) h3.le
    have e : (a * s.vonMises + (1 - a) * t.vonMises) / √3 =
        a * s.sqrtJ2 + (1 - a) * t.sqrtJ2 := by
      rw [Stress.sqrtJ2_eq, Stress.sqrtJ2_eq]; ring
    rw [e, ← Stress.sqrtJ2_eq] at this
    rw [Stress.trace_mix]
    have := mul_le_mul_of_nonneg_left this hq
    have := mix_le h0 h1 hs ht
    linarith

/-! ### The integer tests -/

namespace Stress

theorem misesSq_toReal (s : Stress ℤ) : s.toReal.misesSq = (s.misesSqZ : ℝ) := by
  simp only [misesSq, toReal, map, misesSqZ]
  push_cast
  ring

theorem det_toReal (s : Stress ℤ) : s.toReal.det = (s.detZ : ℝ) := by
  simp only [det, toReal, map, detZ]
  push_cast
  ring

theorem dev3Det_toReal (s : Stress ℤ) : s.toReal.dev3Det = (s.dev3Z.detZ : ℝ) := by
  rw [← det_toReal]
  simp only [dev3Det, dev3Z, toReal, map]
  push_cast
  rfl

theorem normalLeZ_iff (s : Stress ℤ) (b : ℤ) :
    s.normalLeZ b = true ↔ ∀ n, IsUnit3 n → s.toReal.onPlane n n ≤ b := by
  rw [normal_le_iff]
  have e : det ⟨b - s.toReal.xx, b - s.toReal.yy, b - s.toReal.zz, -s.toReal.xy, -s.toReal.yz,
      -s.toReal.xz⟩ = (detZ ⟨b - s.xx, b - s.yy, b - s.zz, -s.xy, -s.yz, -s.xz⟩ : ℝ) := by
    rw [← det_toReal]
    simp only [toReal, map]
    push_cast
    rfl
  rw [e]
  simp only [normalLeZ, Bool.and_eq_true, decide_eq_true_eq, and_assoc, toReal, map]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← Int.cast_nonneg_iff (R := ℝ)]; push_cast; rfl
  · rw [← Int.cast_nonneg_iff (R := ℝ)]; push_cast
    constructor <;> intro h <;> linarith
  · rw [← Int.cast_nonneg_iff (R := ℝ)]

end Stress

namespace Crit

/-- An integer criterion as a real one. -/
def ofZ (c : Crit ℤ) : Crit ℝ := c.map (Int.cast ·)

theorem posWeight_ofZ {c : Crit ℤ} (h : c.PosWeight) : c.ofZ.PosWeight := by
  cases c <;> first | trivial | exact Int.cast_nonneg h

/-- **The integer test decides the criterion** for one state of stress. -/
theorem ok_iff {c : Crit ℤ} (hc : c.PosWeight) (a : ℤ) (s : Stress ℤ) :
    c.ok a s = true ↔ c.ofZ.Holds a s.toReal := by
  cases c with
  | mises l =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, ofZ, map, Holds, Stress.vonMises]
    rw [Real.sqrt_le_iff, Stress.misesSq_toReal, sq]
    exact_mod_cast Iff.rfl
  | tresca l =>
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ofZ, map, Holds,
      and_assoc]
    rw [Stress.shear_le_iff, Stress.misesSq_toReal, Stress.dev3Det_toReal]
    have e : ((3 * (a * l * (a * l)) - 4 * s.misesSqZ) *
        ((3 * (a * l * (a * l)) - s.misesSqZ) * (3 * (a * l * (a * l)) - s.misesSqZ)) +
          s.dev3Z.detZ * s.dev3Z.detZ : ℤ) =
        ((3 * ((a : ℝ) * l) ^ 2 - 4 * s.misesSqZ) * (3 * ((a : ℝ) * l) ^ 2 - s.misesSqZ) ^ 2 +
          (s.dev3Z.detZ : ℝ) ^ 2) := by push_cast; ring
    rw [← e, Int.cast_nonneg_iff, sq]
    refine and_congr (by exact_mod_cast Iff.rfl) (and_congr (by exact_mod_cast Iff.rfl) ?_)
    refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
    have h1 : 0 ≤ 3 * (a * l * (a * l)) - 4 * s.misesSqZ := by linarith
    exact add_nonneg (mul_nonneg h1 (mul_self_nonneg _)) (mul_self_nonneg _)
  | principal t c =>
    simp only [ok, Bool.and_eq_true, ofZ, map, Holds]
    refine and_congr ?_ ?_
    · cases t with
      | none => simp
      | some l => simp [Stress.normalLeZ_iff]
    · cases c with
      | none => simp
      | some l =>
        have e : ∀ n, (s.map (- ·)).toReal.onPlane n n = -s.toReal.onPlane n n := fun n => by
          simp only [Stress.onPlane_eq, Stress.toReal, Stress.map]; push_cast; ring
        simp [Stress.normalLeZ_iff, e, neg_le]
  | druckerPrager p q l =>
    have hq : 0 ≤ q := hc
    have hq' : (0 : ℝ) ≤ q := Int.cast_nonneg hq
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, ofZ, map, Holds]
    rw [← le_sub_iff_add_le', Stress.sqrtJ2, Stress.misesSq_toReal]
    have e : ((a : ℝ) * l - p * s.toReal.trace) =
        ((a * l - p * (s.xx + s.yy + s.zz) : ℤ) : ℝ) := by
      simp only [Stress.trace, Stress.toReal, Stress.map]; push_cast; ring
    rw [e]
    generalize a * l - p * (s.xx + s.yy + s.zz) = r
    have hQ : (0 : ℝ) ≤ s.misesSqZ := by rw [← Stress.misesSq_toReal]; exact Stress.misesSq_nonneg _
    have hs := Real.sq_sqrt (div_nonneg hQ (show (0 : ℝ) ≤ 3 by norm_num))
    set w := √((s.misesSqZ : ℝ) / 3)
    have hw : 0 ≤ w := Real.sqrt_nonneg _
    have hsq : (q * w) ^ 2 = q * q * s.misesSqZ / 3 := by rw [mul_pow, hs]; ring
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (0 : ℝ) ≤ r := Int.cast_nonneg h1
      have h2' : (q * q * s.misesSqZ : ℝ) ≤ 3 * (r * r) := by exact_mod_cast h2
      refine (abs_le_of_sq_le_sq' ?_ h1').2
      rw [hsq]; linarith
    · intro h
      have h1 : (0 : ℝ) ≤ r := le_trans (mul_nonneg hq' hw) h
      refine ⟨Int.cast_nonneg_iff.mp h1, ?_⟩
      have := pow_le_pow_left₀ (mul_nonneg hq' hw) h 2
      rw [hsq] at this
      have : (q * q * s.misesSqZ : ℝ) ≤ 3 * (r * r) := by linarith
      exact_mod_cast this

end Crit

/-! ### Every combination -/

/-- The state `s` plus each load case times its factor: the first with `f 0`, the next with `f 1`,
and so on. -/
def combo : Stress ℝ → List (Dir ℝ) → (ℕ → ℝ) → Stress ℝ
  | s, [], _ => s
  | s, (d, _, _) :: t, f => combo (s.addMul (f 0) d) t (fun i => f (i + 1))

/-- Every factor in its range. -/
def Within : List (Dir ℝ) → (ℕ → ℝ) → Prop
  | [], _ => True
  | (_, lo, hi) :: t, f => (lo ≤ f 0 ∧ f 0 ≤ hi) ∧ Within t (fun i => f (i + 1))

/-- An integer load case as a real one. -/
def dirReal (x : Dir ℤ) : Dir ℝ := (x.1.toReal, (x.2.1 : ℝ), (x.2.2 : ℝ))

theorem combo_mix (a : ℝ) (l : List (Dir ℝ)) : ∀ (s t : Stress ℝ) (f : ℕ → ℝ),
    combo (Stress.mix a s t) l f = Stress.mix a (combo s l f) (combo t l f) := by
  induction l with
  | nil => intro s t f; rfl
  | cons x l ih =>
    intro s t f
    obtain ⟨d, lo, hi⟩ := x
    simp only [combo]
    rw [← ih]
    congr 1
    simp only [Stress.addMul, Stress.mix, Stress.scale, Stress.map, Stress.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem Stress.toReal_addMul (s d : Stress ℤ) (a : ℤ) :
    (s.addMul a d).toReal = s.toReal.addMul a d.toReal := by
  simp only [toReal, map, addMul, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> rfl

/-- `G` is the linear form `g` over the reals. -/
structure IsForm (g : Stress ℤ → ℤ) (G : Stress ℝ → ℝ) : Prop where
  /-- The same value on integers. -/
  cast : ∀ s, G s.toReal = g s
  /-- Linear. -/
  add : ∀ s a d, G (s.addMul a d) = G s + a * G d

section Forms

variable {g : Stress ℤ → ℤ} {G : Stress ℝ → ℝ}

theorem form_le (h : IsForm g G) (l : List (Dir ℤ)) : ∀ (s : Stress ℝ) (acc : ℤ) (f : ℕ → ℝ),
    G s ≤ acc → Within (l.map dirReal) f → G (combo s (l.map dirReal) f) ≤ hiOf g acc l := by
  induction l with
  | nil => intro s acc f hs _; exact hs
  | cons x l ih =>
    intro s acc f hs hf
    obtain ⟨d, lo, hi⟩ := x
    refine ih _ _ _ ?_ hf.2
    have h1 : (lo : ℝ) ≤ f 0 := hf.1.1
    have h2 : f 0 ≤ (hi : ℝ) := hf.1.2
    rw [h.add]
    change G s + f 0 * G d.toReal ≤ _
    rw [h.cast]
    push_cast
    refine add_le_add hs ?_
    rcases le_total 0 (g d : ℝ) with h0 | h0
    · exact (mul_le_mul_of_nonneg_right h2 h0).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right h1 h0).trans (le_max_left _ _)

theorem le_form (h : IsForm g G) (l : List (Dir ℤ)) : ∀ (s : Stress ℝ) (acc : ℤ) (f : ℕ → ℝ),
    acc ≤ G s → Within (l.map dirReal) f → loOf g acc l ≤ G (combo s (l.map dirReal) f) := by
  induction l with
  | nil => intro s acc f hs _; exact hs
  | cons x l ih =>
    intro s acc f hs hf
    obtain ⟨d, lo, hi⟩ := x
    refine ih _ _ _ ?_ hf.2
    have h1 : (lo : ℝ) ≤ f 0 := hf.1.1
    have h2 : f 0 ≤ (hi : ℝ) := hf.1.2
    rw [h.add]
    change _ ≤ G s + f 0 * G d.toReal
    rw [h.cast]
    push_cast
    refine add_le_add hs ?_
    rcases le_total 0 (g d : ℝ) with h0 | h0
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h0)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h0)

theorem abs_form_le (h : IsForm g G) (l : List (Dir ℤ)) (s : Stress ℤ) (f : ℕ → ℝ)
    (hf : Within (l.map dirReal) f) :
    |G (combo s.toReal (l.map dirReal) f)| ≤ magOf g s l := by
  have h1 := form_le h l s.toReal (g s) f (h.cast s).le hf
  have h2 := le_form h l s.toReal (g s) f (h.cast s).ge hf
  unfold magOf
  push_cast
  rw [abs_le]
  constructor
  · linarith [le_max_right (hiOf g (g s) l : ℝ) (-(loOf g (g s) l : ℝ))]
  · exact h1.trans (le_max_left _ _)

theorem sq_form_le (h : IsForm g G) (l : List (Dir ℤ)) (s : Stress ℤ) (f : ℕ → ℝ)
    (hf : Within (l.map dirReal) f) :
    G (combo s.toReal (l.map dirReal) f) ^ 2 ≤ sqOf g s l := by
  have := abs_form_le h l s f hf
  unfold sqOf
  push_cast
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

end Forms

theorem two_misesSq_le (l : List (Dir ℤ)) (s : Stress ℤ) (f : ℕ → ℝ)
    (hf : Within (l.map dirReal) f) :
    2 * (combo s.toReal (l.map dirReal) f).misesSq ≤ twoMisesHi s l := by
  have h1 := sq_form_le (g := fun s => s.xx - s.yy) (G := fun s => s.xx - s.yy)
    ⟨fun s => by simp [Stress.toReal, Stress.map], fun s a d => by simp [Stress.addMul]; ring⟩
    l s f hf
  have h2 := sq_form_le (g := fun s => s.yy - s.zz) (G := fun s => s.yy - s.zz)
    ⟨fun s => by simp [Stress.toReal, Stress.map], fun s a d => by simp [Stress.addMul]; ring⟩
    l s f hf
  have h3 := sq_form_le (g := fun s => s.zz - s.xx) (G := fun s => s.zz - s.xx)
    ⟨fun s => by simp [Stress.toReal, Stress.map], fun s a d => by simp [Stress.addMul]; ring⟩
    l s f hf
  have h4 := sq_form_le (g := Stress.xy) (G := Stress.xy) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ l s f hf
  have h5 := sq_form_le (g := Stress.yz) (G := Stress.yz) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ l s f hf
  have h6 := sq_form_le (g := Stress.xz) (G := Stress.xz) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ l s f hf
  unfold twoMisesHi Stress.misesSq
  push_cast
  linarith

/-- The normal stress on every plane is at most the largest row sum (Gershgorin). -/
theorem normal_le_rows {s : Stress ℝ} {x y z p q r b : ℝ} (hx : s.xx ≤ x) (hy : s.yy ≤ y)
    (hz : s.zz ≤ z) (hp : |s.xy| ≤ p) (hq : |s.yz| ≤ q) (hr : |s.xz| ≤ r) (h1 : x + p + r ≤ b)
    (h2 : y + p + q ≤ b) (h3 : z + q + r ≤ b) (n : Fin 3 → ℝ) (hn : IsUnit3 n) :
    s.onPlane n n ≤ b := by
  have key : ∀ t w a c : ℝ, |t| ≤ w → t * (a * c + c * a) ≤ w * (a ^ 2 + c ^ 2) := by
    intro t w a c h
    have h' := abs_le.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h'.2) (sq_nonneg (a + c)),
      mul_nonneg (by linarith : 0 ≤ w + t) (sq_nonneg (a - c)),
      mul_nonneg ((abs_nonneg t).trans h) (sq_nonneg (a - c)),
      mul_nonneg ((abs_nonneg t).trans h) (sq_nonneg (a + c))]
  have hu : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
      rw [← hn, dotProduct, Fin.sum_univ_three]
    linarith
  rw [Stress.onPlane_eq]
  have k1 := key _ _ (n 0) (n 1) hp
  have k2 := key _ _ (n 1) (n 2) hq
  have k3 := key _ _ (n 0) (n 2) hr
  have m1 := mul_le_mul_of_nonneg_right (show s.xx + p + r ≤ b by linarith) (sq_nonneg (n 0))
  have m2 := mul_le_mul_of_nonneg_right (show s.yy + p + q ≤ b by linarith) (sq_nonneg (n 1))
  have m3 := mul_le_mul_of_nonneg_right (show s.zz + q + r ≤ b by linarith) (sq_nonneg (n 2))
  have hb : b * n 0 ^ 2 + b * n 1 ^ 2 + b * n 2 ^ 2 = b := by rw [← mul_add, ← mul_add, hu, mul_one]
  linarith

/-- **The quick test is enough** for every combination. -/
theorem quick_sound {c : Crit ℤ} (hc : c.PosWeight) {a : ℤ} {s : Stress ℤ} {l : List (Dir ℤ)}
    (h : quick c a s l = true) (f : ℕ → ℝ) (hf : Within (l.map dirReal) f) :
    c.ofZ.Holds a (combo s.toReal (l.map dirReal) f) := by
  have hM := two_misesSq_le l s f hf
  set S := combo s.toReal (l.map dirReal) f with hS
  have hQ := S.misesSq_nonneg
  cases c with
  | mises m =>
    simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) ≤ a * m := by exact_mod_cast h.1
    have h2 : (twoMisesHi s l : ℝ) ≤ 2 * (a * m * (a * m)) := by exact_mod_cast h.2
    refine Real.sqrt_le_iff.mpr ⟨h1, ?_⟩
    change S.misesSq ≤ ((a : ℝ) * m) ^ 2
    linarith
  | tresca m =>
    simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) ≤ a * m := by exact_mod_cast h.1
    have h2 : (2 * twoMisesHi s l : ℝ) ≤ 3 * (a * m * (a * m)) := by exact_mod_cast h.2
    have h3 : 0 ≤ 3 * ((a : ℝ) * m) ^ 2 - 4 * S.misesSq := by linarith
    exact (Stress.shear_le_iff S _).mpr ⟨h1, by linarith,
      add_nonneg (mul_nonneg h3 (sq_nonneg _)) (sq_nonneg _)⟩
  | principal t c =>
    simp only [quick, Bool.and_eq_true] at h
    have p1 := abs_form_le (g := Stress.xy) (G := Stress.xy) ⟨fun _ => rfl, fun _ _ _ => rfl⟩
      l s f hf
    have p2 := abs_form_le (g := Stress.yz) (G := Stress.yz) ⟨fun _ => rfl, fun _ _ _ => rfl⟩
      l s f hf
    have p3 := abs_form_le (g := Stress.xz) (G := Stress.xz) ⟨fun _ => rfl, fun _ _ _ => rfl⟩
      l s f hf
    have fx : IsForm Stress.xx Stress.xx := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    have fy : IsForm Stress.yy Stress.yy := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    have fz : IsForm Stress.zz Stress.zz := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    rw [← hS] at p1 p2 p3
    constructor
    · cases t with
      | none => intro T hT; simp at hT
      | some m =>
        intro T hT n hn
        obtain rfl : (m : ℝ) = T := by simpa [Crit.ofZ, Crit.map] using hT
        have h := h.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        exact normal_le_rows (form_le fx l s.toReal s.xx f le_rfl hf)
          (form_le fy l s.toReal s.yy f le_rfl hf) (form_le fz l s.toReal s.zz f le_rfl hf)
          p1 p2 p3 (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) n hn
    · cases c with
      | none => intro T hT; simp at hT
      | some m =>
        intro T hT n hn
        obtain rfl : (m : ℝ) = T := by simpa [Crit.ofZ, Crit.map] using hT
        have h := h.2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have h1' : (magOf Stress.xy s l + magOf Stress.xz s l - loOf Stress.xx s.xx l : ℝ) ≤
          a * m := by exact_mod_cast h1
        have h2' : (magOf Stress.xy s l + magOf Stress.yz s l - loOf Stress.yy s.yy l : ℝ) ≤
          a * m := by exact_mod_cast h2
        have h3' : (magOf Stress.yz s l + magOf Stress.xz s l - loOf Stress.zz s.zz l : ℝ) ≤
          a * m := by exact_mod_cast h3
        have := normal_le_rows (s := S.scale (-1))
          (x := -(loOf Stress.xx s.xx l : ℝ)) (y := -(loOf Stress.yy s.yy l : ℝ))
          (z := -(loOf Stress.zz s.zz l : ℝ)) (b := a * m)
          (by
            have := le_form fx l s.toReal s.xx f le_rfl hf
            simp only [Stress.scale, Stress.map, neg_one_mul]; exact neg_le_neg this)
          (by
            have := le_form fy l s.toReal s.yy f le_rfl hf
            simp only [Stress.scale, Stress.map, neg_one_mul]; exact neg_le_neg this)
          (by
            have := le_form fz l s.toReal s.zz f le_rfl hf
            simp only [Stress.scale, Stress.map, neg_one_mul]; exact neg_le_neg this)
          (by simpa [Stress.scale, Stress.map] using p1)
          (by simpa [Stress.scale, Stress.map] using p2)
          (by simpa [Stress.scale, Stress.map] using p3)
          (by linarith) (by linarith) (by linarith) n hn
        rw [Stress.onPlane_scale] at this
        linarith
  | druckerPrager p q m =>
    have hq : (0 : ℝ) ≤ q := Int.cast_nonneg hc
    simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at h
    have hI := form_le (g := fun s => p * (s.xx + s.yy + s.zz)) (G := fun s => p * s.trace)
      ⟨fun s => by simp [Stress.toReal, Stress.map, Stress.trace],
        fun s a d => by simp [Stress.addMul, Stress.trace]; ring⟩ l s.toReal
      (p * (s.xx + s.yy + s.zz)) f
      (by simp [Stress.toReal, Stress.map, Stress.trace]) hf
    rw [← hS] at hI
    set H := hiOf (fun s => p * (s.xx + s.yy + s.zz)) (p * (s.xx + s.yy + s.zz)) l
    have h1 : (0 : ℝ) ≤ a * m - H := by exact_mod_cast h.1
    have h2 : (q * q * twoMisesHi s l : ℝ) ≤ 6 * ((a * m - H) * (a * m - H)) := by
      exact_mod_cast h.2
    change p * S.trace + q * √(S.misesSq / 3) ≤ a * m
    have h3 : q * √(S.misesSq / 3) ≤ a * m - H := by
      refine (abs_le_of_sq_le_sq' ?_ h1).2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have := mul_le_mul_of_nonneg_left hM (mul_nonneg hq hq)
      nlinarith
    linarith

/-- **The test of a point decides the criterion for every combination**: every factor anywhere in
its range, not only at its ends. -/
theorem boxOk_iff {c : Crit ℤ} (hc : c.PosWeight) (a : ℤ) (l : List (Dir ℤ)) :
    (∀ x ∈ l, x.2.1 ≤ x.2.2) → ∀ s : Stress ℤ, boxOk c a s l = true ↔
      ∀ f, Within (l.map dirReal) f → c.ofZ.Holds a (combo s.toReal (l.map dirReal) f) := by
  induction l with
  | nil =>
    intro _ s
    rw [boxOk, Crit.ok_iff hc]
    exact ⟨fun h _ _ => h, fun h => h (fun _ => 0) trivial⟩
  | cons x l ih =>
    intro hl s
    obtain ⟨d, lo, hi⟩ := x
    have hlh : lo ≤ hi := hl _ List.mem_cons_self
    have ih := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [boxOk, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, ih, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩) f hf
      · exact quick_sound hc h.2 f hf
      · have h2 : ∀ g, Within (l.map dirReal) g →
            c.ofZ.Holds a (combo (s.addMul hi d).toReal (l.map dirReal) g) := by
          rcases h2 with h2 | h2
          · rwa [← eq_of_beq h2]
          · exact h2
        have r1 := h1 _ hf.2
        have r2 := h2 _ hf.2
        have b1 : (lo : ℝ) ≤ f 0 := hf.1.1
        have b2 : f 0 ≤ (hi : ℝ) := hf.1.2
        rcases hlh.eq_or_lt with e | e
        · have : f 0 = lo := le_antisymm (by rw [e]; exact b2) b1
          rw [Stress.toReal_addMul, ← this] at r1
          exact r1
        · have e' : (0 : ℝ) < hi - lo := by exact_mod_cast sub_pos.mpr e
          set θ : ℝ := (hi - f 0) / (hi - lo) with hθ
          have h0 : 0 ≤ θ := div_nonneg (by linarith) e'.le
          have h1 : θ ≤ 1 := (div_le_one e').mpr (by linarith)
          have := Crit.holds_mix (Crit.posWeight_ofZ hc) h0 h1 r1 r2
          rw [← combo_mix] at this
          have ht : θ * lo + (1 - θ) * hi = f 0 := by
            rw [hθ]; field_simp; ring
          have hm : Stress.mix θ (s.addMul lo d).toReal (s.addMul hi d).toReal =
              s.toReal.addMul (f 0) d.toReal := by
            rw [Stress.toReal_addMul, Stress.toReal_addMul, ← ht]
            simp only [Stress.addMul, Stress.mix, Stress.scale, Stress.map, Stress.mk.injEq]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
          rw [hm] at this
          exact this
    · intro h
      have hlh' : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
      refine Or.inr ⟨fun g hg => ?_, Or.inr fun g hg => ?_⟩
      · have := h (fun i => Nat.casesOn i (lo : ℝ) g) ⟨⟨le_rfl, hlh'⟩, hg⟩
        rw [Stress.toReal_addMul]
        exact this
      · have := h (fun i => Nat.casesOn i (hi : ℝ) g) ⟨⟨hlh', le_rfl⟩, hg⟩
        rw [Stress.toReal_addMul]
        exact this

end StressField

end Englib
