/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Validation.FewTests
public import Englib.Core.Validation.FewTests.Groups

/-!
# What a verified `few-tests-validation` certificate proves

The meaning of `Englib.Cert.Core.Validation.FewTests`, apart so that the checker runs without
Mathlib. The inputs and the values are real numbers.

## Main statements

* `Cert.VerifiedFewTests.le_high`, `Cert.VerifiedFewTests.low_le`: **the claim holds at every point
  of the domain**, for every quantity that has the assumed slopes and of which the tests are true.
* `Cert.VerifiedFewTests.error_le`: **the model is within `maxError` of reality at every point of
  the domain**, if its error has the assumed slopes and each value is within its uncertainty.
* `Cert.VerifiedFewTests.exists_fit`: the claim is not about nothing: such a quantity exists.
* `Cert.VerifiedFewTests.grouped_le_high`, `grouped_low_le`, `grouped_error_le`,
  `grouped_exists_fit`: the same with dimensionless groups.

## Tags

certificate, validation, few tests, model error, trend, slope
-/

@[expose] public section

open Set

namespace Englib.Cert

open Englib.FewTests

/-- The readings of a verified certificate are the intervals of its tests. -/
theorem VerifiedFewTests.reading (V : VerifiedFewTests) {i : ℕ} (hi : i < V.P.tests.size) :
    (V.P.tests.getD i default).lo = (V.readings.getD i default).lo ∧
      (V.P.tests.getD i default).hi = (V.readings.getD i default).hi ∧
      (V.readings.getD i default).predicted.isSome = V.maxError.isSome := by
  have h := V.read
  simp only [readingsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨(h.2 i hi).1.1, (h.2 i hi).1.2, (h.2 i hi).2⟩

/-- **`f ≤ high` on the whole domain**, for every quantity `f` with the assumed slopes of which the
tests are true. -/
theorem VerifiedFewTests.le_high (V : VerifiedFewTests) {f : (Fin V.P.n → ℝ) → ℝ}
    (hf : HasSlopes V.P.slope (boxSet V.P.n V.P.region) f)
    (ht : ∀ t ∈ V.P.tests, t.Holds V.P.n f) {H : ℚ} {p : Cover} (hH : V.P.high = some (H, p)) :
    ∀ x ∈ boxSet V.P.n V.P.dom, f x ≤ H :=
  Problem.le_high V.ok hf ht hH

/-- **`low ≤ f` on the whole domain**, for every quantity `f` with the assumed slopes of which the
tests are true. -/
theorem VerifiedFewTests.low_le (V : VerifiedFewTests) {f : (Fin V.P.n → ℝ) → ℝ}
    (hf : HasSlopes V.P.slope (boxSet V.P.n V.P.region) f)
    (ht : ∀ t ∈ V.P.tests, t.Holds V.P.n f) {L : ℚ} {p : Cover} (hL : V.P.low = some (L, p)) :
    ∀ x ∈ boxSet V.P.n V.P.dom, (L : ℝ) ≤ f x :=
  Problem.low_le V.ok hf ht hL

/-- **The claim is not about nothing**: some quantity has the assumed slopes everywhere, and all
the tests are true of it. -/
theorem VerifiedFewTests.exists_fit (V : VerifiedFewTests) :
    ∃ f, HasSlopes V.P.slope univ f ∧ ∀ t ∈ V.P.tests, t.Holds V.P.n f :=
  Problem.exists_fit V.ok

/-- Test number `i` is true of the reality `g` and of the model `m`: at some point of the box of
the test, the measured value is within its uncertainty of `g`, and the predicted value within its
own of `m`. -/
def VerifiedFewTests.ModelTest {X : Type*} (V : VerifiedFewTests) (S : Set X) (m g : X → ℝ)
    (i : ℕ) : Prop :=
  let r := V.readings.getD i default
  ∃ ξ ∈ S, |g ξ - r.measured| ≤ r.uncertainty ∧
    ∀ p ∈ r.predicted, |m ξ - p| ≤ r.predictedUncertainty

/-- The interval of a test holds the error of the model. -/
theorem VerifiedFewTests.ModelTest.holds {X : Type*} {V : VerifiedFewTests} {S : Set X}
    {m g : X → ℝ} {i : ℕ} (hi : i < V.P.tests.size) (hE : V.maxError.isSome)
    (h : V.ModelTest S m g i) :
    ∃ ξ ∈ S, ((V.P.tests.getD i default).lo : ℝ) ≤ m ξ - g ξ ∧
      m ξ - g ξ ≤ (V.P.tests.getD i default).hi := by
  obtain ⟨h1, h2, h3⟩ := V.reading hi
  obtain ⟨ξ, hξ, hg, hm⟩ := h
  rw [hE, Option.isSome_iff_exists] at h3
  obtain ⟨p, hp⟩ := h3
  have hm := abs_le.1 (hm p hp)
  have hg := abs_le.1 hg
  refine ⟨ξ, hξ, ?_, ?_⟩
  · rw [h1, FewTestsReading.lo, hp]
    push_cast
    linarith [hm.1, hg.2]
  · rw [h2, FewTestsReading.hi, hp]
    push_cast
    linarith [hm.2, hg.1]

theorem VerifiedFewTests.sides (V : VerifiedFewTests) {E : ℚ} (hE : V.maxError = some E) :
    (∃ p, V.P.low = some (-E, p)) ∧ ∃ p, V.P.high = some (E, p) := by
  have h := V.claim
  simp only [errorClaimOk, hE, Bool.and_eq_true, decide_eq_true_eq,
    Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨a, p⟩, h1, h2⟩, ⟨⟨b, q⟩, h3, h4⟩⟩ := h
  simp only at h2 h4
  exact ⟨⟨p, h2 ▸ h1⟩, ⟨q, h4 ▸ h3⟩⟩

/-- **The model `m` is within `maxError` of the reality `g` at every point of the domain**, if the
error `m - g` has the assumed slopes and each test is true. -/
theorem VerifiedFewTests.error_le (V : VerifiedFewTests) {E : ℚ} (hE : V.maxError = some E)
    {m g : (Fin V.P.n → ℝ) → ℝ}
    (hf : HasSlopes V.P.slope (boxSet V.P.n V.P.region) fun x => m x - g x)
    (ht : ∀ i < V.P.tests.size,
      V.ModelTest (boxSet V.P.n (V.P.tests.getD i default).range) m g i) :
    ∀ x ∈ boxSet V.P.n V.P.dom, |m x - g x| ≤ E := by
  obtain ⟨⟨p, hL⟩, q, hH⟩ := V.sides hE
  have hh : ∀ t ∈ V.P.tests, t.Holds V.P.n fun x => m x - g x := by
    intro t htm
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem htm
    have := (ht i hi).holds hi (by simp [hE])
    rw [show V.P.tests.getD i default = V.P.tests[i] by
      simp [Array.getD_eq_getD_getElem?, hi]] at this
    exact this
  intro x hx
  have h1 := V.low_le hf hh hL x hx
  push_cast at h1
  exact abs_le.2 ⟨h1, V.le_high hf hh hH x hx⟩

/-! ### Dimensionless groups -/

theorem VerifiedFewTests.grouped_ok (V : VerifiedFewTests) {G : Grouped} (hG : V.G = some G) :
    G.check V.P = true := by
  simpa [hG] using V.grouped

/-- **`f ≤ high` at every point of the domain of the physical inputs**, for `f` a function `F` of
the groups that has the assumed slopes along them, when the tests are true of `f`. -/
theorem VerifiedFewTests.grouped_le_high (V : VerifiedFewTests) {G : Grouped} (hG : V.G = some G)
    {f : (Fin G.S.n → ℝ) → ℝ} {F : (Fin V.P.n → ℝ) → ℝ}
    (hF : ∀ x, (∀ q, 0 < x q) → f x = F (groupsAt (Grouped.parts (V.grouped_ok hG)).2.1 x))
    (hs : HasSlopes V.P.slope (boxSet V.P.n V.P.region) F)
    (ht : ∀ i < V.P.tests.size, G.TestHolds V.P f i) {H : ℚ} {p : Cover}
    (hH : V.P.high = some (H, p)) : ∀ x ∈ boxSet G.S.n G.dom, f x ≤ H :=
  Grouped.le_high (V.grouped_ok hG) V.ok hF hs ht hH

/-- **`low ≤ f` at every point of the domain of the physical inputs**, as `grouped_le_high`. -/
theorem VerifiedFewTests.grouped_low_le (V : VerifiedFewTests) {G : Grouped} (hG : V.G = some G)
    {f : (Fin G.S.n → ℝ) → ℝ} {F : (Fin V.P.n → ℝ) → ℝ}
    (hF : ∀ x, (∀ q, 0 < x q) → f x = F (groupsAt (Grouped.parts (V.grouped_ok hG)).2.1 x))
    (hs : HasSlopes V.P.slope (boxSet V.P.n V.P.region) F)
    (ht : ∀ i < V.P.tests.size, G.TestHolds V.P f i) {L : ℚ} {p : Cover}
    (hL : V.P.low = some (L, p)) : ∀ x ∈ boxSet G.S.n G.dom, (L : ℝ) ≤ f x :=
  Grouped.low_le (V.grouped_ok hG) V.ok hF hs ht hL

/-- **The model `m` is within `maxError` of the reality `g` at every point of the domain of the
physical inputs**, if the error is a function `F` of the groups with the assumed slopes. -/
theorem VerifiedFewTests.grouped_error_le (V : VerifiedFewTests) {G : Grouped}
    (hG : V.G = some G) {E : ℚ} (hE : V.maxError = some E) {m g : (Fin G.S.n → ℝ) → ℝ}
    {F : (Fin V.P.n → ℝ) → ℝ}
    (hF : ∀ x, (∀ q, 0 < x q) →
      m x - g x = F (groupsAt (Grouped.parts (V.grouped_ok hG)).2.1 x))
    (hs : HasSlopes V.P.slope (boxSet V.P.n V.P.region) F)
    (ht : ∀ i < V.P.tests.size, V.ModelTest (boxSet G.S.n (G.tests.getD i #[])) m g i) :
    ∀ x ∈ boxSet G.S.n G.dom, |m x - g x| ≤ E := by
  obtain ⟨⟨p, hL⟩, q, hH⟩ := V.sides hE
  have hh : ∀ i < V.P.tests.size, G.TestHolds V.P (fun x => m x - g x) i :=
    fun i hi => (ht i hi).holds hi (by simp [hE])
  intro x hx
  have h1 := V.grouped_low_le hG hF hs hh hL x hx
  push_cast at h1
  exact abs_le.2 ⟨h1, V.grouped_le_high hG hF hs hh hH x hx⟩

/-- **The claim is not about nothing**: some quantity is a function of the groups with the assumed
slopes, and all the tests are true of it. -/
theorem VerifiedFewTests.grouped_exists_fit (V : VerifiedFewTests) {G : Grouped}
    (hG : V.G = some G) : ∃ (f : (Fin G.S.n → ℝ) → ℝ) (F : (Fin V.P.n → ℝ) → ℝ),
      (∀ x, (∀ q, 0 < x q) → f x = F (groupsAt (Grouped.parts (V.grouped_ok hG)).2.1 x)) ∧
        HasSlopes V.P.slope univ F ∧ ∀ i < V.P.tests.size, G.TestHolds V.P f i :=
  Grouped.exists_fit (V.grouped_ok hG) V.ok

end Englib.Cert
