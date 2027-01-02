/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Reliability.Exceedance
public import Englib.Cert.Core.Formula.Robust.Meaning
public import Englib.Core.Reliability.Exceedance

/-!
# Exceedance probabilities: what a verified certificate means

## Main statements

* `Cert.VerifiedExceedance.closed_within`: on a cell that is not open, the formula is within the
  limits.
* `Cert.VerifiedExceedance.independent_le`, `Cert.VerifiedExceedance.dependent_le`.
-/

@[expose] public section

open MeasureTheory Englib.Cert

namespace Englib.Cert

/-- The formula is within the limits at the values `x`. -/
def Within (f : Formula) (low high : Option ℚ) (x : ℕ → ℝ) : Prop :=
  (∀ l ∈ low, (l : ℝ) ≤ f.eval x) ∧ ∀ u ∈ high, f.eval x ≤ u

/-- On a cell that is not open, every value of the inputs in its ranges is within the limits. -/
theorem VerifiedExceedance.closed_within (W : VerifiedExceedance) {c : List ℕ}
    (hc : c ∈ massCells W.inputs) (ho : c ∉ openCells W.f W.low W.high W.depth W.inputs)
    {x : ℕ → ℝ} (hx : Formula.InBox (cellBox W.inputs c).toArray x) :
    Within W.f W.low W.high x := by
  refine robustOk_holds (depth := W.depth) ?_ hx
  by_contra h
  exact ho (List.mem_filter.mpr ⟨hc, by simpa using h⟩)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **With independent choices**, the probability of passing a limit is at most `atMost`: `K`
says which cell an outcome is in, with the product probabilities, and `X` the values of the inputs,
which lie in the ranges of that cell. -/
theorem VerifiedExceedance.independent_le (W : VerifiedExceedance) (h : W.potentials = none)
    (K : Ω → List ℕ) (X : Ω → ℕ → ℝ) (hK : ∀ ω, K ω ∈ massCells W.inputs)
    (hX : ∀ ω, Formula.InBox (cellBox W.inputs (K ω)).toArray (X ω))
    (hm : ∀ c ∈ massCells W.inputs, μ.real {ω | K ω = c} = (cellMass W.inputs c : ℝ)) :
    μ.real {ω | ¬ Within W.f W.low W.high (X ω)} ≤ (W.atMost : ℝ) := by
  have hb := Exceedance.le_sum_cells μ K (openCells W.f W.low W.high W.depth W.inputs)
    {ω | ¬ Within W.f W.low W.high (X ω)} fun ω hω => by
      by_contra hc
      exact hω (W.closed_within (hK ω) hc (hX ω))
  have e : ((openCells W.f W.low W.high W.depth W.inputs).map
        fun c => μ.real {ω | K ω = c}) =
      (openCells W.f W.low W.high W.depth W.inputs).map fun c => (cellMass W.inputs c : ℝ) :=
    List.map_congr_left fun c hc => hm c (List.mem_filter.mp hc).1
  rw [e] at hb
  have cast : ∀ l : List (List ℕ), (l.map fun c => (cellMass W.inputs c : ℝ)).sum =
      (((l.map (cellMass W.inputs)).sum : ℚ) : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [cast, ← W.product h] at hb
  exact le_trans hb (by exact_mod_cast W.within)

lemma massCells_spec : ∀ (xs : List MassRanges) (c : List ℕ), c ∈ massCells xs →
    c.length = xs.length ∧ ∀ k < xs.length, c.getD k 0 < (xs.getD k []).length := by
  intro xs
  induction xs with
  | nil => intro c hc; simp [massCells] at hc; simp [hc]
  | cons x xs ih =>
    intro c hc
    simp only [massCells, List.mem_flatMap, List.mem_range, List.mem_map] at hc
    obtain ⟨i, hi, c', hc', rfl⟩ := hc
    obtain ⟨hl, hk⟩ := ih c' hc'
    refine ⟨by simp [hl], fun k hk' => ?_⟩
    cases k with
    | zero => simpa using hi
    | succ k => simpa using hk k (by simpa using hk')

lemma cellPotential_eq : ∀ (u : List (List ℚ)) (c : List ℕ), c.length = u.length →
    cellPotential u c = ∑ k ∈ Finset.range u.length, (u.getD k []).getD (c.getD k 0) 0 := by
  intro u
  induction u with
  | nil => intro c _; cases c <;> simp [cellPotential]
  | cons v u ih =>
    intro c hc
    cases c with
    | nil => simp at hc
    | cons i c =>
      rw [cellPotential, ih c (by simpa using hc), List.length_cons, Finset.sum_range_succ']
      simp [add_comm]

lemma meanPotential_eq : ∀ (xs : List MassRanges) (u : List (List ℚ)), u.length = xs.length →
    meanPotential xs u = ∑ k ∈ Finset.range xs.length,
      ∑ i ∈ Finset.range (xs.getD k []).length,
        (u.getD k []).getD i 0 * ((xs.getD k []).getD i (⟨0, 0⟩, 0)).2 := by
  intro xs
  induction xs with
  | nil => intro u _; cases u <;> simp [meanPotential]
  | cons x xs ih =>
    intro u hu
    cases u with
    | nil => simp at hu
    | cons v u =>
      rw [meanPotential, ih u (by simpa using hu), List.length_cons, Finset.sum_range_succ']
      rw [add_comm]
      congr 1

/-- **Whatever the dependence**, the probability of passing a limit is at most `atMost`: `K ω k`
says in which range input `k` is, with the probability of that range, and `X` the values. Nothing
is assumed about how the inputs depend on each other. -/
theorem VerifiedExceedance.dependent_le (W : VerifiedExceedance) {u : List (List ℚ)}
    (h : W.potentials = some u) (K : Ω → ℕ → ℕ) (C : Ω → List ℕ) (X : Ω → ℕ → ℝ)
    (hC : ∀ ω, C ω ∈ massCells W.inputs)
    (hCK : ∀ ω, ∀ k < W.inputs.length, (C ω).getD k 0 = K ω k)
    (hK : ∀ k i, MeasurableSet {ω | K ω k = i})
    (hX : ∀ ω, Formula.InBox (cellBox W.inputs (C ω)).toArray (X ω))
    (hm : ∀ k < W.inputs.length, ∀ i < (W.inputs.getD k []).length,
      μ.real {ω | K ω k = i} = (((W.inputs.getD k []).getD i (⟨0, 0⟩, 0)).2 : ℝ)) :
    μ.real {ω | ¬ Within W.f W.low W.high (X ω)} ≤ (W.atMost : ℝ) := by
  obtain ⟨hn, hl, hf, hc⟩ := W.dual u h
  have nonneg : ∀ k i, (0 : ℚ) ≤ (u.getD k []).getD i 0 := by
    intro k i
    rcases lt_or_ge k u.length with hk | hk
    · have hv : u.getD k [] ∈ u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
      have all : ∀ q ∈ u.getD k [], (0 : ℚ) ≤ q := fun q hq =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hn _ hv) _ hq)
      generalize u.getD k [] = v at all
      rcases lt_or_ge i v.length with hi | hi
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact all _ (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; exact le_rfl
    · have e : u.getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl
      rw [e]; exact le_rfl
  have hb := Exceedance.le_sum_potentials μ W.inputs.length (fun k => (W.inputs.getD k []).length)
    K hK (fun ω k hk => by
      rw [← hCK ω k hk]; exact (massCells_spec _ _ (hC ω)).2 k hk)
    (fun k i => (((u.getD k []).getD i 0 : ℚ) : ℝ))
    (fun k i => (((W.inputs.getD k []).getD i (⟨0, 0⟩, 0)).2 : ℝ))
    (fun k i => by exact_mod_cast nonneg k i) hm
    {ω | ¬ Within W.f W.low W.high (X ω)} (fun ω hω => by
      have ho : C ω ∈ openCells W.f W.low W.high W.depth W.inputs := by
        by_contra ho
        exact hω (W.closed_within (hC ω) ho (hX ω))
      have h1 := hc _ ho
      rw [cellPotential_eq u _ (by rw [(massCells_spec _ _ (hC ω)).1, hl]), hl] at h1
      have e : ∑ k ∈ Finset.range W.inputs.length, (u.getD k []).getD ((C ω).getD k 0) 0 =
          ∑ k ∈ Finset.range W.inputs.length, (u.getD k []).getD (K ω k) 0 :=
        Finset.sum_congr rfl fun k hk => by rw [hCK ω k (Finset.mem_range.mp hk)]
      rw [e] at h1
      exact_mod_cast h1)
  have total : ∑ k ∈ Finset.range W.inputs.length,
      ∑ i ∈ Finset.range (W.inputs.getD k []).length,
        (((u.getD k []).getD i 0 : ℚ) : ℝ) * (((W.inputs.getD k []).getD i (⟨0, 0⟩, 0)).2 : ℝ) =
      ((meanPotential W.inputs u : ℚ) : ℝ) := by
    rw [meanPotential_eq _ _ hl]
    push_cast
    rfl
  rw [total, ← hf] at hb
  exact le_trans hb (by exact_mod_cast W.within)

end Englib.Cert
