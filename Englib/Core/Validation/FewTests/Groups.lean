/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dimensional
public import Englib.Core.Validation.FewTests
public import Englib.Core.Validation.FewTests.Groups.Defs

/-!
# A few tests in dimensionless groups

A physical relation between `n` quantities is a relation between fewer dimensionless groups
(`Englib.Core.Dimensional`, Buckingham's theorem). A bound from a few tests needs far fewer tests
when it has fewer inputs, so the slopes are better assumed along the groups: the tests and the
domain of use are given in the quantities (a speed, a diameter, a viscosity), the slopes in the
groups (the Reynolds number).

The quantity `f` that is bounded is dimensionless itself (a drag coefficient, a Nusselt number, a
relative error). Each group is a product of integer powers of positive quantities, so over a box
its least and greatest values are at the ends of the intervals.

## Main definitions

* `FewTests.groupBox`, `FewTests.groupsIn`, `FewTests.Grouped.check` (in `Groups.Defs`): the box
  of the groups, and the check that it holds the domain and the tests.

## Main statements

* `FewTests.groups_mem`: the groups of any point of a box of quantities lie in the box of groups.
* `FewTests.Grouped.le_high`, `FewTests.Grouped.low_le`: **a checked claim holds at every point of
  the domain of quantities**, for a quantity that is a function of the groups with the assumed
  slopes and agrees with the tests.
* `FewTests.Grouped.exists_fit`: such a quantity exists, so the claim is not about nothing.
* `FewTests.Grouped.exists_groups`: a quantity that does not depend on the units is a function of
  the groups (from `Dimensional.PiSet.pi_theorem`).

## Implementation notes

The groups of a box of quantities need not fill the box of the groups; the claim is proved on the
whole box of the groups, which is more than is asked for. That is safe, and may ask for more tests.

## Tags

validation, few tests, dimensionless groups, Buckingham, similitude

## Summary

- Contents: a bound from a few tests, with the tests and the domain given in physical quantities
  and the slopes assumed along dimensionless groups
- Results: **the bound holds at every point of the domain of quantities**
-/

@[expose] public section

open Set

namespace Englib

namespace FewTests

open Dimensional

/-- The groups of the values `x` of the quantities, as the inputs of `P`. -/
noncomputable def groupsAt {P : Problem} {S : PiSet} (hn : P.n = S.k) (x : Fin S.n → ℝ) :
    Fin P.n → ℝ := fun j => S.groupValue (Fin.cast hn j) x

/-- The exact value of a group with integer exponents at rational quantities. -/
theorem groupValue_eq {S : PiSet} {i : Fin S.k} (hd : S.intPowB i 1 = true) {x : Fin S.n → ℚ}
    (hx : ∀ q, 0 < x q) : S.groupValue i (fun q => (x q : ℝ)) = (S.powVal i 1 x : ℝ) := by
  simpa using S.groupValue_pow hd hx

/-- **The groups of any point of a box of quantities lie in the box of the groups.** -/
theorem groups_mem {S : PiSet} {X C : Box} (h : groupsIn S X C = true) {x : Fin S.n → ℝ}
    (hx : x ∈ boxSet S.n X) (i : Fin S.k) :
    ((C.getD i (0, 0)).1 : ℝ) ≤ S.groupValue i x ∧ S.groupValue i x ≤ (C.getD i (0, 0)).2 := by
  simp only [groupsIn, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨hpos, h⟩ := h
  obtain ⟨⟨hd, h1⟩, h2⟩ := h i
  have hl : ∀ q : Fin S.n, (0 : ℝ) < (X.getD q (0, 0)).1 := fun q => by exact_mod_cast hpos q
  have hlx : ∀ q : Fin S.n, ((X.getD q (0, 0)).1 : ℝ) ≤ x q := fun q => hx.1 q
  have hxu : ∀ q : Fin S.n, x q ≤ ((X.getD q (0, 0)).2 : ℝ) := fun q => hx.2 q
  have hx0 : ∀ q, 0 < x q := fun q => (hl q).trans_le (hlx q)
  have hu : ∀ q : Fin S.n, 0 < (X.getD q (0, 0)).2 := fun q => by
    exact_mod_cast (hx0 q).trans_le (hxu q)
  have pos : ∀ (top : Bool) (q : Fin S.n),
      0 < if decide (0 ≤ S.G i q) = top then (X.getD q (0, 0)).2 else (X.getD q (0, 0)).1 := by
    intro top q
    split_ifs
    · exact hu q
    · exact hpos q
  constructor
  · refine le_trans (Rat.cast_le.2 h1) ?_
    rw [groupEnd, ← groupValue_eq hd (pos false)]
    refine Finset.prod_le_prod₀ (fun q _ => (Real.rpow_pos_of_pos
      (Rat.cast_pos.2 (pos false q)) _).le) fun q _ => ?_
    by_cases hG : 0 ≤ S.G i q
    · simp only [hG, decide_true, Bool.true_eq_false, ite_false]
      exact Real.rpow_le_rpow (hl q).le (hlx q) (by exact_mod_cast hG)
    · simp only [hG, decide_false, ite_true]
      exact Real.rpow_le_rpow_of_nonpos (hx0 q) (hxu q) (by exact_mod_cast (not_le.1 hG).le)
  · refine le_trans ?_ (Rat.cast_le.2 h2)
    rw [groupEnd, ← groupValue_eq hd (pos true)]
    refine Finset.prod_le_prod₀ (fun q _ => (Real.rpow_pos_of_pos (hx0 q) _).le) fun q _ => ?_
    by_cases hG : 0 ≤ S.G i q
    · simp only [hG, decide_true, ite_true]
      exact Real.rpow_le_rpow (hx0 q).le (hxu q) (by exact_mod_cast hG)
    · simp only [hG, decide_false, Bool.false_eq_true, ite_false]
      exact Real.rpow_le_rpow_of_nonpos (hl q) (hlx q) (by exact_mod_cast (not_le.1 hG).le)

variable {P : Problem} {G : Grouped}

theorem Grouped.parts (h : G.check P = true) :
    G.S.okB = true ∧ P.n = G.S.k ∧ groupsIn G.S G.dom P.dom = true ∧
      ∀ i (hi : i < P.tests.size) (hi' : i < G.tests.size),
        groupsIn G.S G.tests[i] P.tests[i].range = true ∧
          pointOk G.S G.tests[i] (G.points.getD i #[]) P.tests[i].at_ = true := by
  simp only [Grouped.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi hi' => ?_⟩
  simpa [hi, hi'] using h4 i hi

theorem Grouped.size_le (h : G.check P = true) : P.tests.size ≤ G.tests.size := by
  simp only [Grouped.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem Grouped.mem_dom (h : G.check P = true) {x : Fin G.S.n → ℝ}
    (hx : x ∈ boxSet G.S.n G.dom) : groupsAt (Grouped.parts h).2.1 x ∈ boxSet P.n P.dom :=
  ⟨fun j => (groups_mem (Grouped.parts h).2.2.1 hx (Fin.cast (Grouped.parts h).2.1 j)).1,
    fun j => (groups_mem (Grouped.parts h).2.2.1 hx (Fin.cast (Grouped.parts h).2.1 j)).2⟩

/-- Test number `i` is true of the quantity `f` of the physical quantities: at some point of the
box of the test, `f` is in the interval of the test. -/
def Grouped.TestHolds (G : Grouped) (P : Problem) (f : (Fin G.S.n → ℝ) → ℝ) (i : ℕ) : Prop :=
  ∃ ξ ∈ boxSet G.S.n (G.tests.getD i #[]),
    ((P.tests.getD i default).lo : ℝ) ≤ f ξ ∧ f ξ ≤ (P.tests.getD i default).hi

theorem Grouped.holds (h : G.check P = true) {f : (Fin G.S.n → ℝ) → ℝ} {F : (Fin P.n → ℝ) → ℝ}
    (hF : ∀ x, (∀ q, 0 < x q) → f x = F (groupsAt (Grouped.parts h).2.1 x))
    (ht : ∀ i < P.tests.size, G.TestHolds P f i) : ∀ t ∈ P.tests, t.Holds P.n F := by
  intro t htm
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem htm
  have hi' := hi.trans_le (Grouped.size_le h)
  obtain ⟨ξ, hξ, hv⟩ := ht i hi
  have hg := ((Grouped.parts h).2.2.2 i hi hi').1
  rw [show G.tests.getD i #[] = G.tests[i] by simp [Array.getD_eq_getD_getElem?, hi']] at hξ
  rw [show P.tests.getD i default = P.tests[i] by simp [Array.getD_eq_getD_getElem?, hi]] at hv
  have hpos : ∀ q, 0 < ξ q := by
    simp only [groupsIn, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hg
    exact fun q => lt_of_lt_of_le (Rat.cast_pos.2 (hg.1 q)) (hξ.1 q)
  rw [hF ξ hpos] at hv
  exact ⟨_, ⟨fun j => (groups_mem hg hξ (Fin.cast (Grouped.parts h).2.1 j)).1,
    fun j => (groups_mem hg hξ (Fin.cast (Grouped.parts h).2.1 j)).2⟩, hv⟩

theorem Grouped.dom_pos (h : G.check P = true) {x : Fin G.S.n → ℝ}
    (hx : x ∈ boxSet G.S.n G.dom) (q : Fin G.S.n) : 0 < x q := by
  have hg := (Grouped.parts h).2.2.1
  simp only [groupsIn, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hg
  exact lt_of_lt_of_le (Rat.cast_pos.2 (hg.1 q)) (hx.1 q)

/-- **`f ≤ high` at every point of the domain of quantities**, for `f` a function `F` of the groups
that has the assumed slopes along them, when the tests are true of `f`. -/
theorem Grouped.le_high (h : G.check P = true) (hP : P.check = true)
    {f : (Fin G.S.n → ℝ) → ℝ} {F : (Fin P.n → ℝ) → ℝ}
    (hF : ∀ x, (∀ q, 0 < x q) → f x = F (groupsAt (Grouped.parts h).2.1 x))
    (hs : HasSlopes P.slope (boxSet P.n P.region) F)
    (ht : ∀ i < P.tests.size, G.TestHolds P f i) {H : ℚ} {p : Cover}
    (hH : P.high = some (H, p)) : ∀ x ∈ boxSet G.S.n G.dom, f x ≤ H := by
  intro x hx
  rw [hF x (Grouped.dom_pos h hx)]
  exact Problem.le_high hP hs (Grouped.holds h hF ht) hH _ (Grouped.mem_dom h hx)

/-- **`low ≤ f` at every point of the domain of quantities**, as `Grouped.le_high`. -/
theorem Grouped.low_le (h : G.check P = true) (hP : P.check = true)
    {f : (Fin G.S.n → ℝ) → ℝ} {F : (Fin P.n → ℝ) → ℝ}
    (hF : ∀ x, (∀ q, 0 < x q) → f x = F (groupsAt (Grouped.parts h).2.1 x))
    (hs : HasSlopes P.slope (boxSet P.n P.region) F)
    (ht : ∀ i < P.tests.size, G.TestHolds P f i) {L : ℚ} {p : Cover}
    (hL : P.low = some (L, p)) : ∀ x ∈ boxSet G.S.n G.dom, (L : ℝ) ≤ f x := by
  intro x hx
  rw [hF x (Grouped.dom_pos h hx)]
  exact Problem.low_le hP hs (Grouped.holds h hF ht) hL _ (Grouped.mem_dom h hx)

/-- **A quantity that does not depend on the units is a function of the groups**, as `le_high` and
`low_le` ask. That it has the assumed slopes remains an assumption. -/
theorem Grouped.exists_groups (h : G.check P = true) {f : (Fin G.S.n → ℝ) → ℝ}
    (hf : ∀ lam : Fin G.S.m → ℝ, (∀ b, 0 < lam b) → ∀ x : Fin G.S.n → ℝ, (∀ q, 0 < x q) →
      f (G.S.rescale lam x) = f x) :
    ∃ F : (Fin P.n → ℝ) → ℝ, ∀ x, (∀ q, 0 < x q) →
      f x = F (groupsAt (Grouped.parts h).2.1 x) := by
  obtain ⟨F, hF⟩ := G.S.pi_theorem (Grouped.parts h).1 f hf
  refine ⟨fun g => F fun i => g (Fin.cast (Grouped.parts h).2.1.symm i), fun x hx => ?_⟩
  rw [hF x hx]
  rfl

/-- **A checked claim is never about nothing**: some quantity is a function of the groups with the
assumed slopes, and all the tests are true of it. -/
theorem Grouped.exists_fit (h : G.check P = true) (hP : P.check = true) :
    ∃ (f : (Fin G.S.n → ℝ) → ℝ) (F : (Fin P.n → ℝ) → ℝ),
      (∀ x, (∀ q, 0 < x q) → f x = F (groupsAt (Grouped.parts h).2.1 x)) ∧
        HasSlopes P.slope univ F ∧ ∀ i < P.tests.size, G.TestHolds P f i := by
  obtain ⟨F, hs, ht⟩ := Problem.exists_at hP
  refine ⟨fun x => F (groupsAt (Grouped.parts h).2.1 x), F, fun _ _ => rfl, hs,
    fun i hi => ?_⟩
  have hi' := hi.trans_le (Grouped.size_le h)
  obtain ⟨hg, hp⟩ := (Grouped.parts h).2.2.2 i hi hi'
  simp only [groupsIn, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hg
  simp only [pointOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hp
  have hv := ht _ (Array.getElem_mem hi)
  refine ⟨fun q => ((G.points.getD i #[]).getD q 0 : ℝ), ?_, ?_⟩
  · rw [show G.tests.getD i #[] = G.tests[i] by simp [Array.getD_eq_getD_getElem?, hi']]
    exact ⟨fun q => Rat.cast_le.2 (hp.1 q).1, fun q => Rat.cast_le.2 (hp.1 q).2⟩
  · rw [show P.tests.getD i default = P.tests[i] by simp [Array.getD_eq_getD_getElem?, hi]]
    have e : groupsAt (Grouped.parts h).2.1 (fun q => ((G.points.getD i #[]).getD q 0 : ℝ)) =
        P.tests[i].point P.n := by
      funext j
      rw [groupsAt, groupValue_eq (x := fun q => (G.points.getD i #[]).getD q 0)
        (hg.2 (Fin.cast (Grouped.parts h).2.1 j)).1.1
        (fun q => (hg.1 q).trans_le (hp.1 q).1), ← hp.2 (Fin.cast (Grouped.parts h).2.1 j)]
      rfl
    simp only [e]
    exact hv

end FewTests

end Englib
