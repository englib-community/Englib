/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Parallel
public import Englib.Mechanical.Strength.StressField.Combination

/-!
# Stress fields: a strength criterion at every point, for every combination of load cases

A finite element program gives the stresses at many points for a few load cases. The stress of a
combination is the sum of the load cases, each times its factor (a linear model). This file proves
that the checker's test on the numbers of the file decides whether a strength criterion holds at
a point **for every value of the factors in their ranges**, not only for the combinations that a
program computed, and that the peak it finds bounds every point.

## Main definitions

* `StressField.Field.stress`: the stress of a combination at a point.
* `StressField.Field.InRange`: every factor in its range.

## Main statements

* `StressField.Field.stress_eq`: each component is the sum of the load cases' ones, times the
  factors.
* `StressField.Field.test_iff`: the test of a point decides the criterion for every combination.
* `StressField.Field.holds_of_peak`: **the peak bounds every point and every combination**.
* `StressField.Field.exists_not_holds`: **where a test fails, some combination goes beyond the
  limit**.

## Implementation notes

The model says nothing about the stresses themselves: mesh, singular corners, averaging at nodes
and the material's limits are the user's. The limits are the same at all points.

## Tags

von Mises, Tresca, Drucker-Prager, principal stress, load combination, convex, finite element

## Summary

- Contents: stresses of a finite element result against a strength criterion
- Results: **every point and every combination of load factors in ranges**, exact test, both ways

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace StressField

/-! ### Numbers of the file -/

/-- The value of an entry: numerator over denominator. -/
noncomputable def Entry.real (e : Entry) : ℝ := (e.1 : ℝ) / (e.2 : ℝ)

/-- A stress of the file, over the reals. -/
noncomputable def Stress.value (s : Stress Entry) : Stress ℝ := s.map Entry.real

/-- The criterion of the file, over the reals. -/
noncomputable def Crit.real (c : Crit ℚ) : Crit ℝ := c.map (Rat.cast ·)

/-- A load case of the file at the point `p`, over the reals. -/
noncomputable def Case.dir (p : ℕ) (c : Case) : Dir ℝ :=
  ((c.at_ p).value, (c.lo : ℝ), (c.hi : ℝ))

namespace Field

/-- **The stress of a combination** at the point `p`: the sum of the load cases, the case `i` times
its factor `f i` (`stress_eq`). -/
noncomputable def stress (S : Field) (f : ℕ → ℝ) (p : ℕ) : Stress ℝ :=
  combo Stress.zero (S.cases.map (Case.dir p)) f

/-- Every factor in its range. -/
def InRange (S : Field) (f : ℕ → ℝ) : Prop :=
  ∀ i (h : i < S.cases.length), (S.cases[i].lo : ℝ) ≤ f i ∧ f i ≤ (S.cases[i].hi : ℝ)

end Field

theorem combo_form {G : Stress ℝ → ℝ} (hG : ∀ s a d, G (s.addMul a d) = G s + a * G d)
    (l : List (Dir ℝ)) : ∀ (s : Stress ℝ) (f : ℕ → ℝ),
    G (combo s l f) = G s + ∑ i : Fin l.length, f i * G l[i].1 := by
  induction l with
  | nil => intro s f; simp [combo]
  | cons x l ih =>
    intro s f
    obtain ⟨d, lo, hi⟩ := x
    rw [combo, ih, hG]
    simp only [List.length_cons, Fin.sum_univ_succ]
    simp [add_assoc]

/-- Each component of the stress of a combination is the sum over the load cases of the factor times
the component of the load case. -/
theorem Field.stress_eq (S : Field) (f : ℕ → ℝ) (p : ℕ) :
    S.stress f p =
      { xx := ∑ i : Fin S.cases.length, f i * (S.cases[i].at_ p).value.xx
        yy := ∑ i : Fin S.cases.length, f i * (S.cases[i].at_ p).value.yy
        zz := ∑ i : Fin S.cases.length, f i * (S.cases[i].at_ p).value.zz
        xy := ∑ i : Fin S.cases.length, f i * (S.cases[i].at_ p).value.xy
        yz := ∑ i : Fin S.cases.length, f i * (S.cases[i].at_ p).value.yz
        xz := ∑ i : Fin S.cases.length, f i * (S.cases[i].at_ p).value.xz } := by
  have key : ∀ G : Stress ℝ → ℝ, (∀ s a d, G (s.addMul a d) = G s + a * G d) →
      G Stress.zero = 0 → G (S.stress f p) =
        ∑ i : Fin S.cases.length, f i * G (S.cases[i].at_ p).value := by
    intro G hG h0
    rw [stress, combo_form hG, h0, zero_add]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
    simp [Case.dir]
  rw [← key Stress.xx (fun _ _ _ => rfl) rfl, ← key Stress.yy (fun _ _ _ => rfl) rfl,
    ← key Stress.zz (fun _ _ _ => rfl) rfl, ← key Stress.xy (fun _ _ _ => rfl) rfl,
    ← key Stress.yz (fun _ _ _ => rfl) rfl, ← key Stress.xz (fun _ _ _ => rfl) rfl]

theorem within_iff (l : List (Dir ℝ)) : ∀ f : ℕ → ℝ, Within l f ↔
    ∀ i (h : i < l.length), l[i].2.1 ≤ f i ∧ f i ≤ l[i].2.2 := by
  induction l with
  | nil => intro f; simp [Within]
  | cons x l ih =>
    intro f
    obtain ⟨d, lo, hi⟩ := x
    rw [Within, ih]
    constructor
    · rintro ⟨h0, h1⟩ (_ | i) h
      · exact h0
      · exact h1 i (Nat.lt_of_succ_lt_succ h)
    · intro h
      exact ⟨h 0 (Nat.succ_pos _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

theorem Field.within_iff_inRange (S : Field) (p : ℕ) (f : ℕ → ℝ) :
    Within (S.cases.map (Case.dir p)) f ↔ S.InRange f := by
  rw [within_iff]
  simp [InRange, Case.dir]

/-! ### Common denominators -/

theorem lcm_ite (a b : ℕ) : (if a == b then a else Nat.lcm a b) = Nat.lcm a b := by
  split
  · rename_i h; rw [← eq_of_beq h, Nat.lcm_self]
  · rfl

/-- Every denominator of a stress divides `D`. -/
def Stress.DenDvd (s : Stress Entry) (D : ℕ) : Prop :=
  s.xx.2 ∣ D ∧ s.yy.2 ∣ D ∧ s.zz.2 ∣ D ∧ s.xy.2 ∣ D ∧ s.yz.2 ∣ D ∧ s.xz.2 ∣ D

theorem stressDen_dvd (s : Stress Entry) : s.DenDvd (stressDen s) := by
  simp only [stressDen, lcm_ite]
  have hl := Nat.dvd_lcm_left
  have hr := Nat.dvd_lcm_right
  exact ⟨((hl _ _).trans (hl _ _)).trans (hl _ _), ((hr _ _).trans (hl _ _)).trans (hl _ _),
    ((hl _ _).trans (hr _ _)).trans (hl _ _), ((hr _ _).trans (hr _ _)).trans (hl _ _),
    (hl _ _).trans (hr _ _), (hr _ _).trans (hr _ _)⟩

theorem Stress.DenDvd.trans {s : Stress Entry} {a b : ℕ} (h : s.DenDvd a) (hab : a ∣ b) :
    s.DenDvd b :=
  ⟨h.1.trans hab, h.2.1.trans hab, h.2.2.1.trans hab, h.2.2.2.1.trans hab,
    h.2.2.2.2.1.trans hab, h.2.2.2.2.2.trans hab⟩

theorem pointDen_dvd : ∀ (l : List (Stress Entry × ℤ × ℤ)), ∀ x ∈ l, x.1.DenDvd (pointDen l)
  | [], x, hx => by simp at hx
  | [s], x, hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact stressDen_dvd _
  | s :: t :: l, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (stressDen_dvd _).trans (Nat.dvd_lcm_left _ _)
    · exact (pointDen_dvd (t :: l) x hx).trans (Nat.dvd_lcm_right _ _)

theorem over_eq {D : ℕ} (hD : 0 < D) {e : Entry} (h : e.2 ∣ D) : (over D e : ℝ) = D * e.real := by
  obtain ⟨m, rfl⟩ := h
  have h2 : 0 < e.2 := Nat.pos_of_mul_pos_right hD
  have h2' : (e.2 : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  unfold over Entry.real
  split
  · rename_i h
    rw [← eq_of_beq h]
    field_simp
  · rw [Nat.mul_div_cancel_left _ h2]
    push_cast
    field_simp

theorem toReal_over {D : ℕ} (hD : 0 < D) {s : Stress Entry} (h : s.DenDvd D) :
    (s.map (over D)).toReal = s.value.scale D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [Stress.toReal, Stress.map, Stress.value, Stress.scale, Stress.mk.injEq]
  exact ⟨over_eq hD h1, over_eq hD h2, over_eq hD h3, over_eq hD h4, over_eq hD h5, over_eq hD h6⟩

theorem factorDen_pos : ∀ l : List Case, 0 < factorDen l
  | [] => Nat.one_pos
  | c :: t => Nat.mul_pos (Nat.mul_pos c.lo.den_pos c.hi.den_pos) (factorDen_pos t)

theorem factorDen_dvd : ∀ (l : List Case), ∀ c ∈ l, c.lo.den ∣ factorDen l ∧ c.hi.den ∣ factorDen l
  | [], c, hc => by simp at hc
  | d :: t, c, hc => by
    rw [factorDen]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨Dvd.intro _ (by rw [mul_assoc]), Dvd.intro_left _ (by rw [mul_right_comm])⟩
    · exact ⟨(factorDen_dvd t c hc).1.mul_left _, (factorDen_dvd t c hc).2.mul_left _⟩

theorem factor_eq {F E : ℕ} {q : ℚ} (h : q.den ∣ F) :
    ((q.num * ((F / q.den * E * steps : ℕ) : ℤ) : ℤ) : ℝ) = (F * E * steps : ℝ) * (q : ℝ) := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ q.den_pos]
  have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have e : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [e]
  push_cast
  field_simp

theorem Crit.den_pos (c : Crit ℚ) : 0 < c.den := by
  cases c with
  | mises l => exact l.den_pos
  | tresca l => exact l.den_pos
  | principal t c =>
    cases t <;> cases c <;> simp [Crit.den, Rat.den_pos]
  | druckerPrager p q l => exact l.den_pos

theorem Crit.Valid.posWeight {c : Crit ℚ} (h : c.Valid) : c.toZ.PosWeight := by
  cases c <;> try trivial
  exact mul_nonneg (Rat.num_nonneg.mpr h.2.1.le) (Int.natCast_nonneg _)

theorem scaled_le {x m L c N : ℝ} (hc : 0 < c) (hN : c * (m * L) = N) : c * x ≤ N ↔ x ≤ m * L := by
  rw [← hN]
  exact mul_le_mul_iff_right₀ hc

/-- The integer criterion, on stresses and limits multiplied by a common number, says the same. -/
theorem Crit.holds_toZ (c : Crit ℚ) {g m : ℝ} (hg : 0 < g) (s : Stress ℝ) :
    c.toZ.ofZ.Holds (g * m) (s.scale (g * c.den)) ↔ c.real.Holds m s := by
  have cast : ∀ q : ℚ, (q.den : ℝ) * (q : ℝ) = q.num := fun q => by
    exact_mod_cast Rat.den_mul_eq_num q
  have hE : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have hgE := mul_pos hg hE
  cases c with
  | mises l =>
    simp only [Holds, toZ, ofZ, real, map]
    rw [Stress.vonMises_scale hgE.le]
    exact scaled_le hgE (by rw [den, ← cast l]; ring)
  | tresca l =>
    simp only [Holds, toZ, ofZ, real, map]
    refine forall_congr' fun n => forall_congr' fun t => imp_congr_right fun _ =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [Stress.onPlane_scale, abs_mul, abs_of_pos hgE, mul_left_comm]
    exact scaled_le hgE (by rw [den, ← cast l]; ring)
  | principal t c =>
    simp only [Holds, toZ, ofZ, real, map]
    refine and_congr ?_ ?_
    · cases t with
      | none => simp
      | some T =>
        simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
        refine forall_congr' fun n => imp_congr_right fun _ => ?_
        rw [Stress.onPlane_scale]
        refine scaled_le hgE ?_
        simp only [den, Option.map_some, Option.getD_some]
        push_cast
        rw [← cast T]; ring
    · cases c with
      | none => simp
      | some C =>
        simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
        refine forall_congr' fun n => imp_congr_right fun _ => ?_
        rw [Stress.onPlane_scale]
        have key := scaled_le (x := -s.onPlane n n) (m := m) (L := (C : ℝ))
          (N := g * m * ((C.num * ((t.map (·.den)).getD 1 : ℕ) : ℤ) : ℝ)) hgE (by
            simp only [den, Option.map_some, Option.getD_some]
            push_cast
            rw [← cast C]; ring)
        constructor
        · intro h
          have := key.mp (by linarith)
          linarith
        · intro h
          have := key.mpr (by linarith)
          linarith
  | druckerPrager p q l =>
    simp only [Holds, toZ, ofZ, real, map]
    rw [Stress.trace_scale, Stress.sqrtJ2_scale hgE.le]
    have hp : (0 : ℝ) < p.den := by exact_mod_cast p.den_pos
    have hq : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hc := mul_pos hgE (mul_pos hp hq)
    have e : ((p.num * q.den : ℤ) : ℝ) * (g * ((druckerPrager p q l).den : ℝ) * s.trace) +
        ((q.num * p.den : ℤ) : ℝ) * (g * ((druckerPrager p q l).den : ℝ) * s.sqrtJ2) =
        g * ((druckerPrager p q l).den : ℝ) * (p.den * q.den) *
          ((p : ℝ) * s.trace + (q : ℝ) * s.sqrtJ2) := by
      push_cast
      rw [← cast p, ← cast q]; ring
    rw [e]
    refine scaled_le hc ?_
    rw [den]
    push_cast
    rw [← cast l]; ring

/-- Larger limits admit more. -/
theorem Crit.Holds.mono {c : Crit ℚ} (hc : c.Valid) {m m' : ℝ} (hm : m ≤ m') {s : Stress ℝ}
    (h : c.real.Holds m s) : c.real.Holds m' s := by
  have key : ∀ l : ℚ, 0 < l → m * (l : ℝ) ≤ m' * l := fun l hl =>
    mul_le_mul_of_nonneg_right hm (by exact_mod_cast hl.le)
  cases c with
  | mises l => exact le_trans h (key l hc)
  | tresca l => exact fun n t h1 h2 h3 => (h n t h1 h2 h3).trans (key l hc)
  | principal t c =>
    refine ⟨fun T hT n hn => ?_, fun C hC n hn => ?_⟩
    · cases t with
      | none => simp at hT
      | some x =>
        obtain rfl : (x : ℝ) = T := by simpa using hT
        exact (h.1 _ hT n hn).trans (key x (hc.2.1 x rfl))
    · cases c with
      | none => simp at hC
      | some x =>
        obtain rfl : (x : ℝ) = C := by simpa using hC
        exact (neg_le_neg (key x (hc.2.2 x rfl))).trans (h.2 _ hC n hn)
  | druckerPrager p q l => exact le_trans h (key l hc.2.2)

/-! ### The test of a point, on the numbers of the file -/

theorem combo_scale {b e : ℝ} (l : List (Dir ℝ)) : ∀ (s : Stress ℝ) (f : ℕ → ℝ),
    combo (s.scale (b * e)) (l.map fun x => (x.1.scale e, b * x.2.1, b * x.2.2))
      (fun i => b * f i)
      = (combo s l f).scale (b * e) := by
  induction l with
  | nil => intro s f; rfl
  | cons x l ih =>
    intro s f
    obtain ⟨d, lo, hi⟩ := x
    simp only [List.map_cons, combo]
    rw [← ih]
    congr 1
    simp only [Stress.addMul, Stress.scale, Stress.map, Stress.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem within_scale {b e : ℝ} (hb : 0 < b) (l : List (Dir ℝ)) : ∀ f : ℕ → ℝ,
    Within (l.map fun x => (x.1.scale e, b * x.2.1, b * x.2.2)) (fun i => b * f i) ↔
      Within l f := by
  induction l with
  | nil => intro f; rfl
  | cons x l ih =>
    intro f
    obtain ⟨d, lo, hi⟩ := x
    simp only [List.map_cons, Within]
    rw [ih, mul_le_mul_iff_right₀ hb, mul_le_mul_iff_right₀ hb]

namespace Field

variable {S : Field}

/-- The common denominator at a point is not 0 exactly when no entry there has the denominator
0. -/
def DenOk (S : Field) (p : ℕ) : Prop :=
  0 < (dirs (S.cases.map (Case.toZ (factorDen S.cases) S.crit.den)) p).1

theorem denOk_of_test {p k : ℕ} (h : S.test p k = true) : S.DenOk p := by
  simp only [test, dirsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- **The test of a point decides the criterion for every combination**: with `k` steps, whether
every value of the factors in their ranges gives a stress within `k / steps` of the limits. -/
theorem test_iff (hS : S.Valid) {p : ℕ} (hD : S.DenOk p) (k : ℕ) :
    S.test p k = true ↔ ∀ f, S.InRange f → S.crit.real.Holds (k / steps) (S.stress f p) := by
  set F := factorDen S.cases with hF
  set E := S.crit.den with hE
  set l := (S.cases.map (Case.toZ F E)).map fun c => (c.at_ p, c.lo, c.hi) with hl
  have hF0 : (0 : ℝ) < F := by exact_mod_cast factorDen_pos S.cases
  have hE0 : (0 : ℝ) < E := by exact_mod_cast S.crit.den_pos
  have hK : (0 : ℝ) < steps := by norm_num [steps]
  have hDp : 0 < pointDen l := hD
  set D := pointDen l with hDdef
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hDp
  set b : ℝ := F * E * steps with hb
  have hb0 : 0 < b := by positivity
  have hdirs : (l.map fun x => (x.1.map (over D), x.2)).map dirReal =
      (S.cases.map (Case.dir p)).map fun x => (x.1.scale D, b * x.2.1, b * x.2.2) := by
    rw [hl]
    simp only [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    have h1 := pointDen_dvd l (c.at_ p, (c.toZ F E).lo, (c.toZ F E).hi) (by
      rw [hl, List.map_map]; exact List.mem_map.mpr ⟨c, hc, rfl⟩)
    have h2 := factorDen_dvd S.cases c hc
    simp only [Function.comp_apply, dirReal, Case.dir, Case.toZ, Prod.mk.injEq]
    exact ⟨toReal_over hDp h1, factor_eq h2.1, factor_eq h2.2⟩
  have hrange : ∀ x ∈ l.map fun x => (x.1.map (over D), x.2), x.2.1 ≤ x.2.2 := by
    intro x hx
    rw [hl] at hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have h2 := factorDen_dvd S.cases c hc
    have h3 : (c.lo : ℝ) ≤ c.hi := by exact_mod_cast hS.2.2.2 c hc
    have h4 : ((c.toZ F E).lo : ℝ) ≤ (c.toZ F E).hi := by
      rw [Case.toZ, factor_eq h2.1, factor_eq h2.2]
      exact mul_le_mul_of_nonneg_left h3 hb0.le
    exact_mod_cast h4
  have ht : S.test p k = boxOk S.crit.toZ ((k * F * D : ℕ) : ℤ) Stress.zero
      (l.map fun x => (x.1.map (over D), x.2)) := by
    have : S.test p k = (decide (0 < D) && boxOk S.crit.toZ ((k * F * D : ℕ) : ℤ) Stress.zero
      (l.map fun x => (x.1.map (over D), x.2))) := rfl
    rw [this, decide_eq_true hDp, Bool.true_and]
  rw [ht, boxOk_iff hS.1.posWeight _ _ hrange, hdirs]
  have hz : (Stress.zero : Stress ℤ).toReal = Stress.zero.scale (b * D) := by
    simp [Stress.toReal, Stress.scale, Stress.zero, Stress.map]
  have hg : (0 : ℝ) < F * steps * D := by positivity
  have ha : (((k * F * D : ℕ) : ℤ) : ℝ) = F * steps * D * (k / steps) := by
    push_cast; field_simp
  have hs : b * D = F * steps * D * E := by rw [hb]; ring
  have key : ∀ f : ℕ → ℝ, S.crit.toZ.ofZ.Holds ((k * F * D : ℕ) : ℤ)
      (combo (Stress.zero : Stress ℤ).toReal ((S.cases.map (Case.dir p)).map fun x =>
        (x.1.scale D, b * x.2.1, b * x.2.2)) fun i => b * f i) ↔
      S.crit.real.Holds (k / steps) (S.stress f p) := by
    intro f
    rw [hz, combo_scale, ha, hs, Crit.holds_toZ _ hg]
    rfl
  constructor
  · intro h f hf
    exact (key f).mp (h _ ((within_scale hb0 _ f).mpr ((within_iff_inRange S p f).mpr hf)))
  · intro h f hf
    have e : f = fun i => b * (f i / b) := by
      funext i; field_simp
    rw [e] at hf ⊢
    exact (key _).mpr (h _ ((within_iff_inRange S p _).mp ((within_scale hb0 _ _).mp hf)))

theorem test_mono (hS : S.Valid) {p j k : ℕ} (hjk : j ≤ k) (h : S.test p j = true) :
    S.test p k = true := by
  have hD := denOk_of_test h
  rw [test_iff hS hD] at h ⊢
  refine fun f hf => (h f hf).mono hS.1 ?_
  have hK : (0 : ℝ) < steps := by norm_num [steps]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hjk) hK.le

end Field

/-! ### The peak -/

theorem peakFrom_spec {β : Type} {f : ℕ → β} {g : β → ℕ → Bool}
    (mono : ∀ p j k, j ≤ k → g (f p) j = true → g (f p) k = true) :
    ∀ (ps : List ℕ) (k w : ℕ) (r : ℕ × ℕ), peakFrom f g ps k w = some r →
      k ≤ r.1 ∧ ∀ p ∈ ps, g (f p) r.1 = true
  | [], k, w, r, h => by
    simp only [peakFrom, Option.some.injEq] at h
    subst h
    exact ⟨le_rfl, by simp⟩
  | p :: ps, k, w, r, h => by
    rw [peakFrom] at h
    dsimp only at h
    split at h
    · rename_i hk
      obtain ⟨h1, h2⟩ := peakFrom_spec mono ps k w r h
      exact ⟨h1, List.forall_mem_cons.mpr ⟨mono p _ _ h1 hk, h2⟩⟩
    · split at h
      · rename_i hk
        rw [Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨h1, h2⟩ := peakFrom_spec mono ps _ _ r h
        exact ⟨hk.1.le.trans h1, List.forall_mem_cons.mpr ⟨mono p _ _ h1 hk.2, h2⟩⟩
      · simp at h

theorem foldl_larger : ∀ (l : List (Option (ℕ × ℕ))) (a : Option (ℕ × ℕ)) (r : ℕ × ℕ),
    l.foldl larger a = some r → (∃ x, a = some x ∧ x.1 ≤ r.1) ∧
      ∀ o ∈ l, ∃ x, o = some x ∧ x.1 ≤ r.1
  | [], a, r, h => by
    simp only [List.foldl_nil] at h
    exact ⟨⟨r, h, le_rfl⟩, by simp⟩
  | o :: l, a, r, h => by
    obtain ⟨⟨x, hx, hxr⟩, h2⟩ := foldl_larger l (larger a o) r h
    cases a with
    | none => simp [larger] at hx
    | some a =>
      cases o with
      | none => simp [larger] at hx
      | some o =>
        simp only [larger, Option.some.injEq] at hx
        have : a.1 ≤ r.1 ∧ o.1 ≤ r.1 := by
          split at hx <;> subst hx <;> constructor <;> omega
        exact ⟨⟨a, rfl, this.1⟩, List.forall_mem_cons.mpr ⟨⟨o, rfl, this.2⟩, h2⟩⟩

theorem peak_spec {β : Type} {f : ℕ → β} {g : β → ℕ → Bool}
    (mono : ∀ p j k, j ≤ k → g (f p) j = true → g (f p) k = true) {n : ℕ} {r : ℕ × ℕ}
    (h : peak f g n = some r) : ∀ p < n, g (f p) r.1 = true := by
  intro p hp
  rw [peak, Par.map_eq] at h
  have hc : 0 < pointsPerTask := by norm_num [pointsPerTask]
  obtain ⟨x, hx, hxr⟩ := (foldl_larger _ _ _ h).2 _
    (List.mem_map.mpr ⟨p / pointsPerTask, List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hp.le)), rfl⟩)
  refine mono p _ _ hxr ((peakFrom_spec mono _ _ _ _ hx).2 p ?_)
  have h1 := Nat.div_mul_le_self p pointsPerTask
  have h2 := Nat.lt_div_mul_add hc (a := p)
  rw [List.mem_range'_1]
  omega

theorem peakFrom_mem {β : Type} {f : ℕ → β} {g : β → ℕ → Bool} :
    ∀ (ps : List ℕ) (k w : ℕ) (r : ℕ × ℕ), peakFrom f g ps k w = some r → r = (k, w) ∨ r.2 ∈ ps
  | [], k, w, r, h => by
    simp only [peakFrom, Option.some.injEq] at h
    exact Or.inl h.symm
  | p :: ps, k, w, r, h => by
    rw [peakFrom] at h
    dsimp only at h
    split at h
    · exact (peakFrom_mem ps k w r h).imp_right (List.mem_cons_of_mem _)
    · split at h
      · rcases peakFrom_mem ps _ _ r h with e | e
        · exact Or.inr (by rw [e]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ e)
      · simp at h

/-- The point of a peak that is not 0 is one of the points. -/
theorem peak_point {β : Type} {f : ℕ → β} {g : β → ℕ → Bool} {n : ℕ} {r : ℕ × ℕ}
    (h : peak f g n = some r) (h0 : r.1 ≠ 0) : r.2 < n := by
  rw [peak, Par.map_eq] at h
  have key : ∀ (l : List (Option (ℕ × ℕ))) (a : Option (ℕ × ℕ)),
      (∀ x, a = some x → x.1 = 0 ∨ x.2 < n) → (∀ o ∈ l, ∀ x, o = some x → x.1 = 0 ∨ x.2 < n) →
      ∀ x, l.foldl larger a = some x → x.1 = 0 ∨ x.2 < n := by
    intro l
    induction l with
    | nil => intro a ha _ x hx; exact ha x hx
    | cons o l ih =>
      intro a ha hl x hx
      refine ih (larger a o) ?_ (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) x hx
      intro y hy
      cases a with
      | none => simp [larger] at hy
      | some a =>
        cases o with
        | none => simp [larger] at hy
        | some o =>
          simp only [larger, Option.some.injEq] at hy
          split at hy <;> subst hy
          · exact hl _ List.mem_cons_self _ rfl
          · exact ha _ rfl
  refine (key _ _ ?_ ?_ r h).resolve_left h0
  · intro x hx; simp only [Option.some.injEq] at hx; exact Or.inl (by rw [← hx])
  · intro o ho x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ho
    rcases peakFrom_mem _ _ _ _ hx with e | e
    · exact Or.inl (by rw [e])
    · rw [List.mem_range'_1] at e
      exact Or.inr (by omega)

namespace Field

variable {S : Field}

theorem test_of_peak (hS : S.Valid) {r : ℕ × ℕ} (h : S.peak = some r) :
    ∀ p < S.points, S.test p r.1 = true :=
  peak_spec (g := dirsOk S.crit.toZ (factorDen S.cases))
    (fun _ _ _ hjk hj => test_mono hS hjk hj) h

/-- **The peak bounds every point and every combination**: at every point, every value of the
factors in their ranges gives a stress within `k / steps` of the limits, with `k` the peak. -/
theorem holds_of_peak (hS : S.Valid) {r : ℕ × ℕ} (h : S.peak = some r) {p : ℕ}
    (hp : p < S.points) {f : ℕ → ℝ} (hf : S.InRange f) :
    S.crit.real.Holds (r.1 / steps) (S.stress f p) := by
  have := test_of_peak hS h p hp
  exact (test_iff hS (denOk_of_test this) _).mp this f hf

/-- **Where a test fails, some combination of factors in their ranges goes beyond**: a refusal is a
proof too. -/
theorem exists_not_holds (hS : S.Valid) {p k : ℕ} (hD : S.DenOk p) (h : S.test p k = false) :
    ∃ f, S.InRange f ∧ ¬ S.crit.real.Holds (k / steps) (S.stress f p) := by
  by_contra hc
  push Not at hc
  have := (test_iff hS hD k).mpr hc
  rw [h] at this
  exact Bool.false_ne_true this

/-- The same at the peak: one step less is too little for some combination at some point. The point
of the peak is one of the points. -/
theorem exists_not_holds' (hS : S.Valid) {r : ℕ × ℕ} (h : S.peak = some r)
    (ht : S.test r.2 (r.1 - 1) = false) (h0 : r.1 ≠ 0) :
    ∃ f, S.InRange f ∧ ¬ S.crit.real.Holds ((r.1 - 1 : ℕ) / steps) (S.stress f r.2) := by
  have hr : r.2 < S.points := peak_point h h0
  exact exists_not_holds hS (denOk_of_test (test_of_peak hS h _ hr)) ht

/-- The set of factors in range is not empty: the claim is about something. -/
theorem exists_inRange (hS : S.Valid) : ∃ f, S.InRange f := by
  refine ⟨fun i => if h : i < S.cases.length then (S.cases[i].lo : ℝ) else 0, fun i h => ?_⟩
  simp only [h, dite_true]
  exact ⟨le_rfl, by exact_mod_cast hS.2.2.2 _ (List.getElem_mem h)⟩

end Field

end StressField

end Englib
