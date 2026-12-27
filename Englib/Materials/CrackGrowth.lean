/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Defined
public import Englib.Core.Parallel
public import Englib.Materials.CrackGrowth.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Growth of a crack under repeated loads (Paris' law)

A crack grows a little at each cycle, by `C ΔK ^ m`, where `ΔK = Y(a) ΔS √(π a)` is the range of the
stress intensity, `a` the size of the crack, `ΔS` the stress range and `Y` a factor for the shape of
the part. How many cycles does it need from its first size to a critical one? The usual answer
integrates `1 / (C ΔK ^ m)` in floating point. This file bounds it from below, exactly, for every
value of what is not known, and proves the bound for the crack itself, cycle by cycle.

## Main definitions

* `CrackGrowth.Data.growth`: the growth in one cycle.
* `CrackGrowth.Data.History`: the sizes of a crack, cycle after cycle: it does not shrink, and
  grows in each cycle by at most the growth of the law, for some value of each input in its range.
  The values may change from cycle to cycle.

## Main statements

* `CrackGrowth.Data.growth_eq`: the growth is `C (Y S √(π a)) ^ m`.
* `CrackGrowth.Data.size_le`: **the crack does not pass the critical size within the cycles
  claimed**.
* `CrackGrowth.Data.cycles_le_integral`: **the usual integral is at least the cycles claimed**, for
  every fixed value of the inputs.
* `CrackGrowth.Data.intensity_le`: up to the critical size, the greatest stress intensity is at most
  the toughness.

## Implementation notes

The sizes are cut into steps. On each, interval arithmetic bounds the growth in one cycle; the
bound is not allowed to fall from one step to the next, so that a cycle that crosses the end of a
step is counted rightly. Small cracks, retardation after an overload and a threshold below which
the crack stops are not in the law; the last two only make a crack slower.

## References

* D. Roylance, *Fatigue*, module of the course 3.11 of the Massachusetts Institute of Technology,
  2001 (the law: equation 2; the number of cycles for a central crack in a wide plate: problem 5),
  <https://web.mit.edu/course/3/3.11/www/modules/fatigue.pdf>

## Tags

fatigue crack growth, Paris law, stress intensity, damage tolerance, fracture

## Summary

- Contents: growth of a crack under cycles (Paris' law)
- Results: **the cycles to a critical size are at least a number, for every value in ranges**

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace CrackGrowth

/-! ### Counting cycles through steps -/

/-- Steps from the size `c`, each with a width and a bound of the growth in one cycle: `P a r` says
that a crack of size `a` may grow by `r` in one cycle. The bounds never fall, starting from `m`. -/
def Steps (P : ℝ → ℝ → Prop) : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | _, _, [] => True
  | c, m, (w, R) :: t => 0 ≤ w ∧ m ≤ R ∧
      (∀ a r, c ≤ a → a ≤ c + w → P a r → r ≤ R) ∧ Steps P (c + w) R t

/-- The age of a crack of size `a`: the cycles needed at least to come from `c` to `a`, each step
counted with its bound. -/
noncomputable def age : ℝ → List (ℝ × ℝ) → ℝ → ℝ
  | _, [], _ => 0
  | c, (w, R) :: t, a => (min (max a c) (c + w) - c) / R + age (c + w) t a

/-- The width of all steps. -/
def width (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.fst).sum

/-- The cycles of all steps. -/
noncomputable def cyclesOf (l : List (ℝ × ℝ)) : ℝ := (l.map fun x => x.1 / x.2).sum

variable {P : ℝ → ℝ → Prop}

theorem age_sub_le : ∀ (l : List (ℝ × ℝ)) {c m a b : ℝ}, 0 < m → Steps P c m l → a ≤ b →
    age c l b - age c l a ≤ (max b c - max a c) / m
  | [], c, m, a, b, hm, _, hab => by
    simp only [age, sub_self]
    exact div_nonneg (sub_nonneg.mpr (max_le_max_right _ hab)) hm.le
  | (w, R) :: t, c, m, a, b, hm, ⟨hw, hmR, _, ht⟩, hab => by
    have hR := hm.trans_le hmR
    have ih := age_sub_le t hR ht hab
    have e : ∀ x : ℝ, min (max x c) (c + w) + max x (c + w) = max x c + (c + w) := fun x => by
      have h1 : max x (c + w) = max (max x c) (c + w) := by
        rw [max_assoc, max_eq_right (show c ≤ c + w by linarith)]
      rw [h1, min_add_max]
    have h0 : 0 ≤ max b c - max a c := sub_nonneg.mpr (max_le_max_right _ hab)
    have h1 : age c ((w, R) :: t) b - age c ((w, R) :: t) a ≤ (max b c - max a c) / R := by
      simp only [age]
      have : (max b c - max a c) / R = (min (max b c) (c + w) - min (max a c) (c + w)) / R +
          (max b (c + w) - max a (c + w)) / R := by
        rw [← add_div]; congr 1; linarith [e a, e b]
      rw [this]
      have e2 : (min (max b c) (c + w) - c) / R - (min (max a c) (c + w) - c) / R =
          (min (max b c) (c + w) - min (max a c) (c + w)) / R := by ring
      linarith
    exact h1.trans (div_le_div_of_nonneg_left h0 hm hmR)

/-- **One cycle adds at most 1 to the age**, also when it crosses the end of a step. -/
theorem age_step : ∀ (l : List (ℝ × ℝ)) {c m a b r : ℝ}, 0 < m → Steps P c m l → P a r →
    (a ≤ c → r ≤ m) → a ≤ b → b ≤ a + r → age c l b - age c l a ≤ 1
  | [], c, m, a, b, r, _, _, _, _, _, _ => by simp [age]
  | (w, R) :: t, c, m, a, b, r, hm, hs, hP, hr, hab, hb => by
    have hR := hm.trans_le hs.2.1
    have hmax : max b c - max a c ≤ b - a := by
      rcases le_total a c with h | h
      · rw [max_eq_right h]
        rcases le_total b c with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [max_eq_left h, max_eq_left (h.trans hab)]
    rcases le_or_gt a c with h | h
    · refine (age_sub_le _ hm hs hab).trans ((div_le_one hm).mpr ?_)
      linarith [hr h]
    · rcases le_or_gt a (c + w) with h' | h'
      · have hs' : Steps P c R ((w, R) :: t) := ⟨hs.1, le_rfl, hs.2.2.1, hs.2.2.2⟩
        refine (age_sub_le _ hR hs' hab).trans ((div_le_one hR).mpr ?_)
        linarith [hs.2.2.1 a r h.le h' hP]
      · have e : ∀ x, a ≤ x → min (max x c) (c + w) = c + w := fun x hx =>
          min_eq_right ((h'.le.trans hx).trans (le_max_left _ _))
        have ih := age_step t hR hs.2.2.2 hP (fun h2 => absurd h' (not_lt.mpr h2)) hab hb
        simp only [age, e a le_rfl, e b hab]
        linarith

theorem age_first : ∀ (l : List (ℝ × ℝ)) {c m a : ℝ}, Steps P c m l → a ≤ c → age c l a = 0
  | [], _, _, _, _, _ => rfl
  | (w, R) :: t, c, m, a, hs, h => by
    have hw : c ≤ c + w := by linarith [hs.1]
    rw [age, max_eq_right h, min_eq_left hw, sub_self, zero_div, zero_add]
    exact age_first t hs.2.2.2 (h.trans hw)

theorem width_nonneg : ∀ (l : List (ℝ × ℝ)) {c m : ℝ}, Steps P c m l → 0 ≤ width l
  | [], _, _, _ => le_rfl
  | (w, R) :: t, c, m, hs => by
    have := width_nonneg t hs.2.2.2
    simp only [width, List.map_cons, List.sum_cons] at this ⊢
    linarith [hs.1]

theorem age_last : ∀ (l : List (ℝ × ℝ)) {c m a : ℝ}, Steps P c m l → c + width l ≤ a →
    age c l a = cyclesOf l
  | [], _, _, _, _, _ => rfl
  | (w, R) :: t, c, m, a, hs, h => by
    have h0 := width_nonneg t hs.2.2.2
    have e : width ((w, R) :: t) = w + width t := rfl
    rw [e] at h
    have h1 : c + w ≤ a := by linarith
    have ih := age_last t hs.2.2.2 (a := a) (by linarith)
    rw [age, min_eq_right (h1.trans (le_max_left _ _)), ih]
    simp only [cyclesOf, List.map_cons, List.sum_cons]
    ring

/-- **A crack needs all the cycles of the steps**: starting at `c` or below, with growths that `P`
allows, its size is at most the end of the steps for as many cycles as the steps count. -/
theorem size_le_of_steps {l : List (ℝ × ℝ)} {c m A : ℝ} (hm : 0 < m) (hs : Steps P c m l)
    (hA : c + width l ≤ A) {a : ℕ → ℝ} (h0 : a 0 ≤ c)
    (hstep : ∀ n, a n ≤ A → ∃ r, P (a n) r ∧ (a n ≤ c → r ≤ m) ∧ a n ≤ a (n + 1) ∧
      a (n + 1) ≤ a n + r) {N : ℕ} (hN : (N : ℝ) < cyclesOf l) : ∀ n ≤ N, a n ≤ A := by
  have key : ∀ n ≤ N, a n ≤ A ∧ age c l (a n) ≤ n := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨h0.trans (by linarith [width_nonneg l hs]), by rw [age_first l hs h0]; simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨r, hP, hr, hab, hb⟩ := hstep n h1
      have h3 := age_step l hm hs hP hr hab hb
      have h4 : age c l (a (n + 1)) ≤ (n + 1 : ℕ) := by push_cast; linarith
      refine ⟨?_, h4⟩
      by_contra hc
      rw [age_last l hs (hA.trans (not_le.mp hc).le)] at h4
      have : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
      linarith
  exact fun n hn => (key n hn).1

/-- The integral of one over a growth is at least the cycles of the steps. -/
theorem cyclesOf_le_integral : ∀ (l : List (ℝ × ℝ)) {c m : ℝ} {f : ℝ → ℝ}, Steps P c m l →
    (∀ a, c ≤ a → a ≤ c + width l → 0 < f a ∧ P a (f a)) →
    IntervalIntegrable (fun a => 1 / f a) MeasureTheory.volume c (c + width l) →
    cyclesOf l ≤ ∫ a in c..(c + width l), 1 / f a
  | [], c, m, f, _, _, _ => by simp [cyclesOf, width]
  | (w, R) :: t, c, m, f, hs, hf, hi => by
    have h0 := width_nonneg t hs.2.2.2
    have e : width ((w, R) :: t) = w + width t := rfl
    rw [e, ← add_assoc] at hi ⊢
    rw [e] at hf
    have hw : c ≤ c + w := by linarith [hs.1]
    have hw' : c + w ≤ c + w + width t := by linarith
    have hm : c + w ∈ Set.uIcc c (c + w + width t) := by
      rw [Set.uIcc_of_le (hw.trans hw')]; exact ⟨hw, hw'⟩
    have i1 : IntervalIntegrable (fun a => 1 / f a) MeasureTheory.volume c (c + w) :=
      hi.mono_set (Set.uIcc_subset_uIcc_left hm)
    have i2 : IntervalIntegrable (fun a => 1 / f a) MeasureTheory.volume (c + w)
        (c + w + width t) := hi.mono_set (Set.uIcc_subset_uIcc_right hm)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have ih := cyclesOf_le_integral t (f := f) hs.2.2.2
      (fun a h1 h2 => hf a (hw.trans h1) (by linarith)) i2
    have h1 : w / R ≤ ∫ a in c..(c + w), 1 / f a := by
      have hc : ∫ _ in c..(c + w), 1 / R = w / R := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on hw intervalIntegrable_const i1 fun a ha => ?_
      obtain ⟨g1, g2⟩ := hf a ha.1 (by linarith [ha.2])
      exact one_div_le_one_div_of_le g1 (hs.2.2.1 a _ ha.1 ha.2 g2)
    simp only [cyclesOf, List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-! ### The law -/

namespace Data

variable {d : Data}

/-- The values `x` of the inputs, the crack size (`x 0`) left free, are in their ranges: the inputs
of the geometry factor from 1 on, then the stress range, `C`, `m`, and the greatest stress if
given. -/
def InRange (d : Data) (x : ℕ → ℝ) : Prop :=
  ∀ i (h : i < (d.inputs ++ ([d.stress, d.constant, d.exponent] ++
    (d.fracture.map (·.1)).toList)).length),
    Interval.Mem (x (i + 1)) (Formula.toR (d.inputs ++ ([d.stress, d.constant, d.exponent] ++
      (d.fracture.map (·.1)).toList))[i])

/-- The growth in one cycle, for the values `x` of the inputs, the crack size being `x 0`. -/
noncomputable def growth (d : Data) (x : ℕ → ℝ) : ℝ := Formula.eval x d.rate

/-- The range of the stress intensity, `Y S √(π a)`. -/
noncomputable def range (d : Data) (x : ℕ → ℝ) : ℝ :=
  Formula.eval x d.geometry * x (d.inputs.length + 1) * √(Real.pi * x 0)

/-- The greatest stress intensity of a cycle. -/
noncomputable def greatest (d : Data) (x : ℕ → ℝ) : ℝ :=
  Formula.eval x d.geometry * x (d.inputs.length + 4) * √(Real.pi * x 0)

/-- **The sizes of a crack, cycle after cycle**: at the start in its range; it does not shrink; and,
up to the critical size, it grows in each cycle by at most the growth of the law, for some values
of the inputs in their ranges, which may change from cycle to cycle. -/
def History (d : Data) (a : ℕ → ℝ) : Prop :=
  ((d.first.lo : ℝ) ≤ a 0 ∧ a 0 ≤ d.first.hi) ∧ ∀ n, a n ≤ a (n + 1) ∧
    (a n ≤ d.critical → ∃ x : ℕ → ℝ, x 0 = a n ∧ d.InRange x ∧ a (n + 1) ≤ a n + d.growth x)

theorem inBox_box {x : ℕ → ℝ} {I : Interval ℚ} (h : d.InRange x) (h1 : (I.lo : ℝ) ≤ x 0)
    (h2 : x 0 ≤ I.hi) : Formula.InBox (d.box I) x := by
  intro i hi
  cases i with
  | zero => exact ⟨h1, h2⟩
  | succ i => exact h i (by simpa [box] using hi)

theorem rateHi_spec {I : Interval ℚ} {R : ℚ} (h : d.rateHi I = some R) :
    0 < R ∧ ∀ x, d.InRange x → (I.lo : ℝ) ≤ x 0 → x 0 ≤ I.hi →
      d.growth x ≤ R ∧ 0 < d.range x ∧
        ∀ p ∈ d.fracture, d.greatest x ≤ p.2 := by
  unfold rateHi at h
  by_cases hs : d.safeOn I = true
  · rw [ite_eq_left hs] at h
    cases hJ : Formula.encloseQ (d.box I) d.rate with
    | none => rw [hJ] at h; simp at h
    | some J =>
      rw [hJ] at h
      dsimp only at h
      by_cases hpos : 0 < J.hi
      · rw [ite_eq_left hpos] at h
        obtain rfl := Option.some.inj h
        refine ⟨hpos, fun x hx h1 h2 => ?_⟩
        have hb := inBox_box hx h1 h2
        rw [Formula.encloseQ_eq] at hJ
        have hdef := Formula.defined_of_enclose hb _ hJ
        refine ⟨(Formula.mem_enclose hb _ hJ).2, hdef.2.2.2, fun p hp => ?_⟩
        obtain ⟨S, k⟩ := p
        rw [Option.mem_def] at hp
        unfold safeOn at hs
        rw [hp] at hs
        dsimp only at hs
        cases hL : Formula.encloseQ (d.box I) (d.intensity (d.inputs.length + 4)) with
        | none => rw [hL] at hs; simp at hs
        | some L =>
          rw [hL] at hs
          rw [Formula.encloseQ_eq] at hL
          exact Formula.le_of_enclose hb hL (of_decide_eq_true hs)
      · rw [ite_eq_right hpos] at h; simp at h
  · rw [ite_eq_right hs] at h; simp at h

/-- **The growth in one cycle is Paris' law**, `C ΔK ^ m`, for a stress intensity range above 0. -/
theorem growth_eq (x : ℕ → ℝ) (h : 0 < d.range x) : d.growth x =
    x (d.inputs.length + 2) * d.range x ^ x (d.inputs.length + 3) := by
  rw [Real.rpow_def_of_pos h, mul_comm (Real.log _)]
  rfl

/-- What a crack may do in a cycle. -/
def Allowed (d : Data) (a r : ℝ) : Prop := ∃ x : ℕ → ℝ, x 0 = a ∧ d.InRange x ∧ r = d.growth x

theorem count_spec {f : Interval ℚ → Option ℚ}
    (hf : ∀ I R, f I = some R → 0 < R ∧ ∀ a r, (I.lo : ℝ) ≤ a → a ≤ I.hi → d.Allowed a r →
      r ≤ R) : ∀ (n : ℕ) (c m : ℚ) (k : ℕ), 0 < m →
    count ((d.steps n c).map fun I => (I.hi - I.lo, f I)) m = some k →
    ∃ l : List (ℝ × ℝ), Steps d.Allowed c m l ∧ (k : ℝ) ≤ parts * cyclesOf l ∧
      c + width l = ((d.steps n c).getLastD ⟨0, c⟩).hi
  | 0, c, m, k, _, h => by
    simp only [steps, List.map_nil, count, Option.some.injEq] at h
    exact ⟨[], trivial, by simp [← h, cyclesOf], by simp [steps, width]⟩
  | n + 1, c, m, k, hm, h => by
    rw [steps] at h ⊢
    split at h
    · rename_i hlt
      rw [ite_eq_left hlt]
      simp only [List.map_cons] at h
      cases hr : f ⟨c, d.next c⟩ with
      | none => rw [hr] at h; simp [count] at h
      | some r =>
        rw [hr] at h
        simp only [count] at h
        obtain ⟨k', hk', hk⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hr0, hr1⟩ := hf _ _ hr
        have hR : 0 < max r m := lt_max_of_lt_left hr0
        obtain ⟨l, hl, hle, hend⟩ := count_spec hf n (d.next c) (max r m) k' hR hk'
        have hlt' : (c : ℝ) < d.next c := by exact_mod_cast hlt
        refine ⟨(((d.next c - c : ℚ) : ℝ), ((max r m : ℚ) : ℝ)) :: l,
          ⟨by push_cast; linarith, by exact_mod_cast le_max_right r m, ?_, ?_⟩, ?_, ?_⟩
        · intro a s h1 h2 hs
          push_cast at h2
          exact (hr1 a s h1 (by linarith) hs).trans (by exact_mod_cast le_max_left r m)
        · have e : (c : ℝ) + ((d.next c - c : ℚ) : ℝ) = d.next c := by push_cast; ring
          rw [e]; exact hl
        · rw [← hk]
          simp only [cyclesOf, List.map_cons, List.sum_cons] at hle ⊢
          have hw : (0 : ℚ) ≤ (d.next c - c) / max r m * parts :=
            mul_nonneg (div_nonneg (sub_nonneg.mpr hlt.le) hR.le) (Nat.cast_nonneg _)
          have hfl : ((((d.next c - c) / max r m * parts).floor.toNat : ℕ) : ℝ) ≤
              ((d.next c - c : ℚ) : ℝ) / ((max r m : ℚ) : ℝ) * parts := by
            have h1 : ((((d.next c - c) / max r m * parts).floor.toNat : ℕ) : ℚ) ≤
                (d.next c - c) / max r m * parts := by
              have h2 : 0 ≤ ((d.next c - c) / max r m * parts).floor := Rat.le_floor_iff.mpr
                (by simpa using hw)
              have h3 : ((((d.next c - c) / max r m * parts).floor.toNat : ℕ) : ℚ) =
                  (((d.next c - c) / max r m * parts).floor : ℚ) := by
                exact_mod_cast Int.toNat_of_nonneg h2
              rw [h3]; exact Rat.floor_le _
            exact_mod_cast h1
          push_cast at hfl ⊢
          linarith
        · have e : width ((((d.next c - c : ℚ) : ℝ), ((max r m : ℚ) : ℝ)) :: l) =
              ((d.next c - c : ℚ) : ℝ) + width l := rfl
          have e2 : ((d.steps n (d.next c)).getLastD ⟨c, d.next c⟩).hi =
              ((d.steps n (d.next c)).getLastD ⟨0, d.next c⟩).hi := by
            cases d.steps n (d.next c) with
            | nil => rfl
            | cons y ys => rw [List.getLastD_cons, List.getLastD_cons]
          rw [e, List.getLastD_cons, e2, ← hend]
          push_cast
          ring
    · rename_i hlt
      rw [ite_eq_right hlt]
      simp only [List.map_nil, count, Option.some.injEq] at h
      exact ⟨[], trivial, by simp [← h, cyclesOf], by simp [width]⟩

/-- What the test gives: steps whose bounds hold for every value in the ranges. -/
theorem check_spec (h : d.Check) : ∃ (l : List (ℝ × ℝ)) (m : ℚ), 0 < m ∧
    d.rateHi d.first = some m ∧ Steps d.Allowed d.first.hi m l ∧
    (d.first.hi : ℝ) + width l = d.critical ∧ (d.cycles : ℝ) < cyclesOf l ∧
    ∀ I ∈ d.steps maxSteps d.first.hi, (d.rateHi I).isSome := by
  obtain ⟨hv, hend, k, hk, hlt⟩ := h
  rw [Option.mem_def, total] at hk
  cases hm : d.rateHi d.first with
  | none => rw [hm] at hk; simp at hk
  | some m =>
    rw [hm] at hk
    simp only [table, Par.map_eq] at hk
    have hf : ∀ I R, d.rateHi I = some R → 0 < R ∧ ∀ a r, (I.lo : ℝ) ≤ a → a ≤ I.hi →
        d.Allowed a r → r ≤ R := by
      intro I R hR
      obtain ⟨h1, h2⟩ := rateHi_spec hR
      refine ⟨h1, ?_⟩
      rintro a r ha hb ⟨x, rfl, hx, rfl⟩
      exact (h2 x hx ha hb).1
    have hm0 := (rateHi_spec hm).1
    obtain ⟨l, hl, hle, hw⟩ := count_spec hf _ _ _ _ hm0 hk
    refine ⟨l, m, hm0, rfl, hl, ?_, ?_, ?_⟩
    · rw [hw]
      have hc : 0 < d.critical := (hv.2.2.2.2.1.1.trans_le hv.2.2.2.2.1.2).trans hv.2.2.2.2.2.1
      cases hs : d.steps maxSteps d.first.hi with
      | nil => rw [hs] at hend; simp only [List.getLastD_nil] at hend; linarith
      | cons y ys => rw [hs] at hend; rw [List.getLastD_cons] at hend ⊢; rw [hend]
    · have hp : (0 : ℝ) < parts := by norm_num [parts]
      have h1 : (d.cycles * parts : ℝ) < k := by exact_mod_cast hlt
      by_contra hn
      have := mul_le_mul_of_nonneg_right (not_lt.mp hn) hp.le
      linarith
    · have key : ∀ (L : List (Interval ℚ)) (m : ℚ) (k : ℕ),
          count (L.map fun I => (I.hi - I.lo, d.rateHi I)) m = some k →
          ∀ I ∈ L, (d.rateHi I).isSome := by
        intro L
        induction L with
        | nil => intro m k _ I hI; simp at hI
        | cons J L ih =>
          intro m k h I hI
          rw [List.map_cons] at h
          cases hJ : d.rateHi J with
          | none => rw [hJ] at h; simp [count] at h
          | some R =>
            rw [hJ] at h
            simp only [count] at h
            obtain ⟨k', hk', _⟩ := Option.map_eq_some_iff.mp h
            rcases List.mem_cons.mp hI with rfl | hI
            · rw [hJ]; rfl
            · exact ih _ _ hk' I hI
      exact key _ _ _ hk

/-- **The crack does not pass the critical size within the cycles claimed**, whatever the values of
the inputs in their ranges, also when they change from cycle to cycle. -/
theorem size_le (h : d.Check) {a : ℕ → ℝ} (ha : d.History a) :
    ∀ n ≤ d.cycles, a n ≤ d.critical := by
  obtain ⟨l, m, hm, hrate, hl, hw, hN, _⟩ := check_spec h
  have hlo : ∀ n, (d.first.lo : ℝ) ≤ a n := by
    intro n
    induction n with
    | zero => exact ha.1.1
    | succ n ih => exact ih.trans (ha.2 n).1
  refine size_le_of_steps (P := d.Allowed) (m := m) (by exact_mod_cast hm) hl hw.le ha.1.2
    (fun n hn => ?_) hN
  obtain ⟨x, hx0, hx, hgrow⟩ := (ha.2 n).2 hn
  refine ⟨d.growth x, ⟨x, hx0, hx, rfl⟩, fun hc => ?_, (ha.2 n).1, hgrow⟩
  exact ((rateHi_spec hrate).2 x hx (by rw [hx0]; exact hlo n) (by rw [hx0]; exact hc)).1

/-- The values of the inputs with the crack size `a`. -/
def withSize (x : ℕ → ℝ) (a : ℝ) : ℕ → ℝ := fun i => if i = 0 then a else x i

theorem inRange_withSize {x : ℕ → ℝ} (hx : d.InRange x) (a : ℝ) : d.InRange (withSize x a) :=
  fun i hi => by simpa [withSize] using hx i hi

theorem growth_pos (hv : d.Valid) {x : ℕ → ℝ} (hx : d.InRange x) : 0 < d.growth x := by
  have h1 := hx (d.inputs.length + 1) (by simp)
  have e : (d.inputs ++ ([d.stress, d.constant, d.exponent] ++
      (d.fracture.map (·.1)).toList))[d.inputs.length + 1]'(by simp) = d.constant := by
    rw [List.getElem_append_right (by omega)]; simp
  rw [e] at h1
  have h2 : (0 : ℝ) < d.constant.lo := by exact_mod_cast hv.2.2.1.1
  exact mul_pos (h2.trans_le h1.1) (Real.exp_pos _)

/-- **The usual integral is at least the cycles claimed**: for every fixed value of the inputs in
their ranges, the integral of `1 / (C ΔK ^ m)` from the first size to the critical one. (That the
function can be integrated is a hypothesis: it holds for every continuous geometry factor.) -/
theorem cycles_le_integral (h : d.Check) {x : ℕ → ℝ} (hx : d.InRange x)
    (hi : IntervalIntegrable (fun a => 1 / d.growth (withSize x a)) MeasureTheory.volume
      d.first.hi d.critical) :
    (d.cycles : ℝ) ≤ ∫ a in (d.first.hi : ℝ)..d.critical, 1 / d.growth (withSize x a) := by
  obtain ⟨l, m, _, _, hl, hw, hN, _⟩ := check_spec h
  rw [← hw] at hi ⊢
  refine hN.le.trans (cyclesOf_le_integral l hl (fun a _ _ => ?_) hi)
  exact ⟨growth_pos h.1 (inRange_withSize hx a),
    withSize x a, by simp [withSize], inRange_withSize hx a, rfl⟩

/-- Every size from the first to the critical one is in a step. -/
theorem mem_steps : ∀ (n : ℕ) (c : ℚ) (a : ℝ), (c : ℝ) ≤ a →
    a ≤ (((d.steps n c).getLastD ⟨0, c⟩).hi : ℝ) → a = c ∨
      ∃ I ∈ d.steps n c, (I.lo : ℝ) ≤ a ∧ a ≤ I.hi
  | 0, c, a, h1, h2 => Or.inl (le_antisymm h2 h1)
  | n + 1, c, a, h1, h2 => by
    rw [steps] at h2 ⊢
    split at h2
    · rename_i hlt
      rw [ite_eq_left hlt]
      by_cases ha : a ≤ d.next c
      · exact Or.inr ⟨_, List.mem_cons_self, h1, ha⟩
      · have ha := not_le.mp ha
        have e2 : ((d.steps n (d.next c)).getLastD ⟨c, d.next c⟩).hi =
            ((d.steps n (d.next c)).getLastD ⟨0, d.next c⟩).hi := by
          cases d.steps n (d.next c) with
          | nil => rfl
          | cons y ys => rw [List.getLastD_cons, List.getLastD_cons]
        rw [List.getLastD_cons, e2] at h2
        rcases mem_steps n (d.next c) a ha.le h2 with e | ⟨I, hI, h⟩
        · exact absurd e ha.ne'
        · exact Or.inr ⟨I, List.mem_cons_of_mem _ hI, h⟩
    · rename_i hlt
      rw [ite_eq_right hlt]
      exact Or.inl (le_antisymm h2 h1)

/-- At every size from the least first one to the critical one, for every value of the inputs in its
range, the range of the stress intensity is above 0 (so the formula of the law has its usual
meaning), and **the greatest stress intensity is at most the toughness**, if given. -/
theorem intensity_le (h : d.Check) {x : ℕ → ℝ} (hx : d.InRange x) (h1 : (d.first.lo : ℝ) ≤ x 0)
    (h2 : x 0 ≤ d.critical) : 0 < d.range x ∧ ∀ p ∈ d.fracture, d.greatest x ≤ p.2 := by
  obtain ⟨l, m, _, hrate, _, _, _, hall⟩ := check_spec h
  have hc : 0 < d.critical :=
    (h.1.2.2.2.2.1.1.trans_le h.1.2.2.2.2.1.2).trans h.1.2.2.2.2.2.1
  by_cases ha : x 0 ≤ d.first.hi
  · exact ((rateHi_spec hrate).2 x hx h1 ha).2
  · have ha := not_le.mp ha
    have hend := h.2.1
    have e : ((d.steps maxSteps d.first.hi).getLastD ⟨0, d.first.hi⟩).hi = d.critical := by
      cases hs : d.steps maxSteps d.first.hi with
      | nil => rw [hs] at hend; simp only [List.getLastD_nil] at hend; linarith
      | cons y ys => rw [hs] at hend; rw [List.getLastD_cons] at hend ⊢; exact hend
    rcases mem_steps maxSteps d.first.hi (x 0) ha.le (by rw [e]; exact h2) with e | ⟨I, hI, h3, h4⟩
    · exact absurd e ha.ne'
    · obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (hall I hI)
      exact ((rateHi_spec hR).2 x hx h3 h4).2

/-- With valid data, some values of the inputs are in their ranges, and a crack that grows by the
full law in each cycle is a `History`: the theorems are about something. -/
theorem exists_history (hv : d.Valid) : ∃ (x : ℕ → ℝ) (a : ℕ → ℝ), d.InRange x ∧ d.History a ∧
    ∀ n, a (n + 1) = a n + d.growth (withSize x (a n)) := by
  obtain ⟨v1, v2, v3, v4, v5, _, _, v8⟩ := hv
  let L := d.inputs ++ ([d.stress, d.constant, d.exponent] ++ (d.fracture.map (·.1)).toList)
  have hL : ∀ I ∈ L, I.lo ≤ I.hi := by
    intro I hI
    rcases List.mem_append.mp hI with h | h
    · exact v1 I h
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact v2.2
        · exact v3.2
        · exact v4.2
      · cases hf : d.fracture with
        | none => rw [hf] at h; simp at h
        | some p =>
          rw [hf] at h
          obtain rfl : I = p.1 := by simpa using h
          exact (v8 p hf).2.1
  let x : ℕ → ℝ := fun i => match i with
    | 0 => 0
    | i + 1 => if h : i < L.length then (L[i].lo : ℝ) else 0
  have hx : d.InRange x := by
    intro i hi
    have hi' : i < L.length := hi
    have e : x (i + 1) = (L[i].lo : ℝ) := by simp only [x, dite_eq_left hi']
    rw [e]
    have h2 : (L[i].lo : ℝ) ≤ L[i].hi := by exact_mod_cast hL _ (List.getElem_mem hi')
    exact ⟨le_rfl, h2⟩
  let a : ℕ → ℝ := fun n => Nat.rec (d.first.lo : ℝ) (fun _ b => b + d.growth (withSize x b)) n
  have ha : ∀ n, a (n + 1) = a n + d.growth (withSize x (a n)) := fun _ => rfl
  have hpos : ∀ b, 0 < d.growth (withSize x b) := fun b =>
    growth_pos ⟨v1, v2, v3, v4, v5, ‹_›, ‹_›, v8⟩ (inRange_withSize hx b)
  have h5 : (d.first.lo : ℝ) ≤ d.first.hi := by exact_mod_cast v5.2
  refine ⟨x, a, hx, ⟨⟨le_rfl, h5⟩, fun n => ⟨?_, fun _ => ?_⟩⟩, ha⟩
  · rw [ha]; linarith [hpos (a n)]
  · exact ⟨withSize x (a n), by simp [withSize], inRange_withSize hx _, (ha n).le⟩

end Data

end CrackGrowth

end Englib
