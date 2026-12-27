/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Structure.Shakedown
public import Mathlib.Data.Matrix.Block

/-!
# Shakedown of a structure made of parts

The theorems of `Englib.Core.Structure.Shakedown` for a structure given by its parts (bars, beams,
points of a body), as a certificate describes it: each part has a few internal forces, their
coefficients in the equations of equilibrium, a flexibility matrix and linear limits.

## Main definitions

* `Shakedown.equilibrium`, `Shakedown.flexibility`: the matrices of the whole structure.
* `Shakedown.Strength`: the internal forces within the limits of every part.

## Main statements

* `Shakedown.shakes_down`: residual forces that pass the check at a load factor `f` bound the total
  plastic work of every history at a load factor `g < f` by `workBoundQ`.
* `Shakedown.keeps_yielding`: beyond the bound `upperQ` of a mechanism that passes the check, the
  plastic strain never stops changing in a history that keeps coming back to every corner.

## Implementation notes

The limits are linear. For a curved yield surface (von Mises, or a section under axial force and
moment), planes inside it are on the safe side for `shakes_down`, which holds for every convex
strength that contains the linear one; for `keeps_yielding`, take planes around it.

## Tags

shakedown, discrete structure, truss, frame, yield surface

## Summary

- Contents: shakedown of trusses, frames and discretised bodies, from the data of their parts
- Results: **a bound of the total plastic work of every load history**, or **plastic flow that never
  ends**
-/

@[expose] public section

open Matrix Set

namespace Englib

namespace Shakedown

variable {E d : ℕ} (el : Fin E → Part)

/-- The internal forces of the structure, one index per part and internal force. -/
abbrev Idx := (e : Fin E) × Fin (el e).size

/-- The real form of a field. -/
def Field.real {el : Fin E → Part} (s : Field el) : Idx el → ℝ := fun a => s a.1 a.2

/-- The matrix of the equations of equilibrium. -/
def equilibrium (d : ℕ) : Matrix (Fin d) (Idx el) ℝ := Matrix.of fun q a =>
  (((el a.1).columns a.2).map fun p => if p.1 = (q : ℕ) then (p.2 : ℝ) else 0).sum

/-- The flexibility matrix: one block per part. -/
noncomputable def flexibility : Matrix (Idx el) (Idx el) ℝ :=
  blockDiagonal' fun e => Matrix.of fun i j => ((el e).flex i j : ℝ)

/-- The internal forces within the limits of every part. -/
def Strength : Set (Idx el → ℝ) :=
  {x | ∀ e, ∀ r ∈ (el e).limits, ∑ i, (r.1 i : ℝ) * x ⟨e, i⟩ ≤ r.2}

/-- The real form of a vector of nodal values. -/
def nodal (d : ℕ) (p : Array Rat) : Fin d → ℝ := fun q => (p.getD q 0 : ℝ)

/-- The real load of a corner. -/
def Corner.real {el : Fin E → Part} (d : ℕ) (c : Corner el) : Load (Fin d) (Idx el) :=
  (nodal d c.load, c.imposed.real)

theorem convex_strength : Convex ℝ (Strength el) := by
  intro x hx y hy a b ha hb hab e r hr
  have h1 := mul_le_mul_of_nonneg_left (hx e r hr) ha
  have h2 := mul_le_mul_of_nonneg_left (hy e r hr) hb
  have e1 : ∑ i, (r.1 i : ℝ) * (a • x + b • y) ⟨e, i⟩ =
      a * ∑ i, (r.1 i : ℝ) * x ⟨e, i⟩ + b * ∑ i, (r.1 i : ℝ) * y ⟨e, i⟩ := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : (r.2 : ℝ) = a * r.2 + b * r.2 := by rw [← add_mul, hab, one_mul]
  rw [e1, e2]
  exact add_le_add h1 h2

section Sums

theorem psum_eq {n : ℕ} (f : Fin n → ℚ) : ((psum f : ℚ) : ℝ) = ∑ i, (f i : ℝ) := by
  rw [psum, MatQ.sum_eq, Rat.cast_sum]

theorem sum_flatMap_finRange {β : Type*} {n : ℕ} (g : Fin n → List β) (f : β → ℝ) :
    (((List.finRange n).flatMap g).map f).sum = ∑ i, ((g i).map f).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Fin.sum_univ_def]
  rfl

theorem size_gather (l : List (ℕ × ℚ)) (t : Array ℚ) :
    (l.foldl (fun t p => t.modify p.1 (· + p.2)) t).size = t.size := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih, Array.size_modify]

theorem gather_getD (l : List (ℕ × ℚ)) (t : Array ℚ) {q : ℕ} (hq : q < t.size) :
    (((l.foldl (fun t p => t.modify p.1 (· + p.2)) t).getD q 0 : ℚ) : ℝ) =
      (t.getD q 0 : ℝ) + (l.map fun p => if p.1 = q then (p.2 : ℝ) else 0).sum := by
  induction l generalizing t with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih _ (by rwa [Array.size_modify]), List.map_cons, List.sum_cons,
      ← add_assoc]
    congr 1
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases h : p.1 = q
    · subst h; simp [hq]
    · simp [h]

end Sums

variable {el}

theorem balanced_real {s : Field el} {p : Array Rat} (hp : p.size = d) (h : BalancedQ el s p) :
    equilibrium el d *ᵥ s.real = nodal d p := by
  subst hp
  funext q
  have hs : (Array.replicate p.size (0 : ℚ)).size = p.size := Array.size_replicate
  have h1 := gather_getD (terms el s) (Array.replicate p.size 0) (q := q) (by rw [hs]; exact q.isLt)
  rw [show (terms el s).foldl (fun t p => t.modify p.1 (· + p.2)) (Array.replicate p.size 0) = p
    from h] at h1
  have h0 : (Array.replicate p.size (0 : ℚ)).getD q 0 = 0 := by simp
  rw [h0, Rat.cast_zero, zero_add] at h1
  rw [nodal, h1, terms, sum_flatMap_finRange, mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_flatMap_finRange]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [equilibrium, of_apply, Field.real, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp, ite_mul, zero_mul, Rat.cast_mul]

theorem strain_real (hc : ∀ e i, ∀ t ∈ (el e).columns i, t.1 < d) (u : Array Rat) :
    (strainOf el u).real = nodal d u ᵥ* equilibrium el d := by
  funext ⟨e, i⟩
  simp only [Field.real, strainOf, vecMul, dotProduct, equilibrium, of_apply, nodal]
  have hh := hc e i
  generalize (el e).columns i = l at hh ⊢
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hh p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [ih fun t ht => hh t (List.mem_cons_of_mem _ ht)]
    congr 1
    rw [Finset.sum_eq_single (⟨p.1, hp⟩ : Fin d)]
    · simp [mul_comm]
    · intro q _ hq
      rw [ite_eq_right fun h => hq (Fin.ext h.symm), mul_zero]
    · simp

theorem flex_mulVec (x : Idx el → ℝ) (e : Fin E) (i : Fin (el e).size) :
    (flexibility el *ᵥ x) ⟨e, i⟩ = ∑ j, ((el e).flex i j : ℝ) * x ⟨e, j⟩ := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single e]
  · simp only [flexibility, blockDiagonal'_apply_eq, of_apply]
  · intro e' _ he
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [flexibility, blockDiagonal'_apply_ne _ _ _ he.symm, zero_mul]
  · simp

theorem elastic_real {c : Corner el} (hc : ∀ e i, ∀ t ∈ (el e).columns i, t.1 < d) (h : c.OK d) :
    Elastic (equilibrium el d) (flexibility el) (c.real d) c.s.real := by
  refine ⟨balanced_real h.1 h.2.1, nodal d c.u, ?_⟩
  rw [← strain_real hc]
  funext ⟨e, i⟩
  rw [Pi.add_apply, flex_mulVec]
  have := congrArg (Rat.cast (K := ℝ)) (h.2.2 e i)
  rw [Rat.cast_add, psum_eq] at this
  simpa [Field.real, Corner.real] using this

/-- The flexibility of a structure whose parts pass the check is symmetric and positive definite. -/
theorem stores {κ : Fin E → ℚ} {L : ∀ e, Fin (el e).size → Fin (el e).size → ℚ}
    {D : ∀ e, Fin (el e).size → ℚ} (h : ∀ e, (el e).OK d (κ e) (L e) (D e)) :
    ∃ k, Stores (flexibility el) k := by
  have hpsd := fun e => MatQ.psdCert_iff.1 (h e).2.2.2.2.2
  have hsym : ∀ e i j, (el e).flex i j = (el e).flex j i := fun e i j => by
    have : MatQ.sub (el e).flex (MatQ.smul (κ e) MatQ.one) i j =
        MatQ.sub (el e).flex (MatQ.smul (κ e) MatQ.one) j i :=
      congrFun (congrFun (hpsd e).transpose_eq j) i
    simp only [MatQ.sub, MatQ.smul, MatQ.one, MatQ.diagonal] at this
    by_cases hij : i = j
    · rw [hij]
    · simpa [hij, Ne.symm hij] using this
  have hpart : ∀ e (x : Fin (el e).size → ℝ), (κ e : ℝ) * ∑ i, x i * x i ≤
      ∑ i, x i * ∑ j, ((el e).flex i j : ℝ) * x j := fun e x => by
    have h0 : 0 ≤ ∑ i, x i *
        ∑ j, (((el e).flex i j - κ e * (if i = j then 1 else 0) : ℚ) : ℝ) * x j :=
      ((hpsd e).map_rat (K := ℝ)).nonneg x
    have e1 : ∀ i, x i * ∑ j, (((el e).flex i j - κ e * (if i = j then 1 else 0) : ℚ) : ℝ) * x j =
        x i * ∑ j, ((el e).flex i j : ℝ) * x j - κ e * (x i * x i) := fun i => by
      have : ∀ j, (((el e).flex i j - κ e * (if i = j then 1 else 0) : ℚ) : ℝ) * x j =
          ((el e).flex i j : ℝ) * x j - if i = j then (κ e : ℝ) * x j else 0 := fun j => by
        split <;> push_cast <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    linarith
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ ∀ e, k ≤ κ e := by
    rcases isEmpty_or_nonempty (Fin E) with hE | hE
    · exact ⟨1, one_pos, fun e => hE.elim e⟩
    · obtain ⟨e₀, he⟩ := Finite.exists_min κ
      exact ⟨κ e₀, by exact_mod_cast (h e₀).2.2.2.2.1, fun e => by exact_mod_cast he e⟩
  refine ⟨k, ?_, hk0, fun x => ?_⟩
  · rw [flexibility, blockDiagonal'_transpose]
    congr 1
    funext e i j
    simp only [transpose_apply, of_apply, hsym e j i]
  · simp only [dotProduct, Fintype.sum_sigma, Finset.mul_sum, flex_mulVec]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := hpart e fun i => x ⟨e, i⟩
    have h2 : 0 ≤ ∑ i, x ⟨e, i⟩ * x ⟨e, i⟩ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h3 := mul_le_mul_of_nonneg_right (hk e) h2
    simp only [← Finset.mul_sum] at h1 ⊢
    linarith

theorem energy_real (ρ : Field el) :
    ((energyQ el ρ : ℚ) : ℝ) = 1 / 2 * (ρ.real ⬝ᵥ flexibility el *ᵥ ρ.real) := by
  rw [energyQ, dotProduct, Fintype.sum_sigma, Rat.cast_div, Rat.cast_list_sum, List.map_map,
    ← Fin.sum_univ_def]
  simp only [Function.comp, psum_eq, Rat.cast_mul, flex_mulVec, Field.real, Rat.cast_ofNat]
  ring

/-- **Shakedown, from a residual field that passes the check.** Let `ρ` be safe at the load factor
`f`, and `0 < g < f`. Then in every history whose loads stay in `g` times the polytope of the
corners `cs`, in any order and for any time, the total plastic work is at most `workBoundQ el f g
ρ`. The strength `Y` may be any convex set that contains the linear limits of the parts. -/
theorem shakes_down {κ : Fin E → ℚ} {L : ∀ e, Fin (el e).size → Fin (el e).size → ℚ}
    {D : ∀ e, Fin (el e).size → ℚ} (h : ∀ e, (el e).OK d (κ e) (L e) (D e))
    {cs : List (Corner el)} (hcs : ∀ c ∈ cs, c.OK d) {f g : ℚ} {ρ : Field el}
    (hs : SafeQ el d cs f ρ) (hg : 0 < g) (hgf : g < f) {Y : Set (Idx el → ℝ)} (hY : Convex ℝ Y)
    (hsub : Strength el ⊆ Y)
    (H : History (equilibrium el d) (flexibility el) Y
      (convexHull ℝ (range fun i : Fin cs.length => (g : ℝ) • cs[i].real d))) {t : ℝ} (ht : 0 ≤ t) :
    H.work t ≤ workBoundQ el f g ρ := by
  obtain ⟨k, hk⟩ := stores h
  have hc : ∀ e i, ∀ t ∈ (el e).columns i, t.1 < d := fun e => (h e).2.2.2.1
  have hf : 0 < f := hg.trans hgf
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hgf' : (g : ℝ) < f := by exact_mod_cast hgf
  have hρ : equilibrium el d *ᵥ ρ.real = 0 := by
    rw [balanced_real (by simp) hs.1]; funext q; simp [nodal]
  have key := H.work_le hk hY (s := fun i => (g : ℝ) • cs[i].s.real)
    (fun i => (elastic_real hc (hcs _ (List.getElem_mem _))).smul (g : ℝ))
    (ρ := ((g : ℝ) / f) • ρ.real) (by rw [mulVec_smul, hρ, smul_zero]) (α := (f : ℝ) / g)
    (by rwa [one_lt_div hg']) (fun i => hsub ?_) ht
  · refine key.trans (le_of_eq ?_)
    rw [workBoundQ]
    push_cast
    rw [energy_real, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 : (f : ℝ) - g ≠ 0 := by linarith
    have h2 : (f : ℝ) / g - 1 ≠ 0 := by
      rw [div_sub_one hg'.ne']; exact div_ne_zero h1 hg'.ne'
    field_simp
  · intro e r hr
    have h1 := hs.2 cs[i] (List.getElem_mem _) e r hr
    have h2 : ((psum fun j => r.1 j * (f * cs[i].s e j + ρ e j) : ℚ) : ℝ) ≤ r.2 := by
      exact_mod_cast h1
    rw [psum_eq] at h2
    refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans h2
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Field.real]
    push_cast
    field_simp

section Mechanism

theorem work_plastic_le {lam : Multipliers E} (hl : ∀ e, ∀ x ∈ lam e, 0 ≤ x) {τ : Idx el → ℝ}
    (hτ : τ ∈ Strength el) : τ ⬝ᵥ (plasticOf el lam).real ≤ (plasticWork el lam : ℝ) := by
  rw [dotProduct, Fintype.sum_sigma, plasticWork, Rat.cast_list_sum, List.map_map,
    ← Fin.sum_univ_def]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [Function.comp, Field.real, plasticOf]
  have h1 := hτ e
  have h2 := hl e
  generalize (el e).limits = rs at h1 ⊢
  generalize lam e = xs at h2 ⊢
  induction rs generalizing xs with
  | nil => simp
  | cons r rs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have hx : (0 : ℝ) ≤ x := by exact_mod_cast h2 x List.mem_cons_self
      have h3 := mul_le_mul_of_nonneg_left (h1 r List.mem_cons_self) hx
      have h4 := ih (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) xs
        fun x hx => h2 x (List.mem_cons_of_mem _ hx)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul,
        mul_add, Finset.sum_add_distrib]
      refine add_le_add ((le_of_eq ?_).trans h3) h4
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem workOn_real (s x : Field el) : ((workOn el s x : ℚ) : ℝ) = s.real ⬝ᵥ x.real := by
  rw [dotProduct, Fintype.sum_sigma, workOn, Rat.cast_list_sum, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp, psum_eq, Rat.cast_mul, Field.real]

theorem cast_sum_getElem {α : Type*} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = ∑ i : Fin l.length, (f l[i] : ℝ) := by
  rw [Rat.cast_list_sum, List.map_map, Fin.sum_univ_def]
  conv_lhs => rw [← List.map_getElem_finRange (l := l)]
  rw [List.map_map]
  rfl

/-- **Beyond the bound of a mechanism the plastic flow never ends.** Let the mechanism `cs, v` pass
the check, and let `γ` be any load factor above `upperQ`. Then in every history that comes back to
`γ` times every corner after any time, the plastic strain changes again after any time. The strength
`Y` may be any set inside the linear limits of the parts. -/
theorem keeps_yielding {κ : Fin E → ℚ} {L : ∀ e, Fin (el e).size → Fin (el e).size → ℚ}
    {D : ∀ e, Fin (el e).size → ℚ} (h : ∀ e, (el e).OK d (κ e) (L e) (D e))
    {cs : List (Corner el × Multipliers E)} (hcs : ∀ c ∈ cs, c.1.OK d) {v : Array Rat}
    (hm : MechanismQ el cs v) {γ : ℝ} (hγ : (upperQ el cs : ℝ) < γ) {Y : Set (Idx el → ℝ)}
    (hY : Y ⊆ Strength el) {P : Set (Load (Fin d) (Idx el))}
    (H : History (equilibrium el d) (flexibility el) Y P)
    (again : ∀ T, ∀ i : Fin cs.length, ∃ t, T ≤ t ∧ H.load t = γ • cs[i].1.real d) {T : ℝ}
    (hT : 0 ≤ T) : ∃ t, T ≤ t ∧ H.e t ≠ H.e T := by
  obtain ⟨k, hk⟩ := stores h
  have hc : ∀ e i, ∀ t ∈ (el e).columns i, t.1 < d := fun e => (h e).2.2.2.1
  obtain ⟨h0, h1, h2⟩ := hm
  have hne : cs ≠ [] := by rintro rfl; simp [elasticWork] at h2
  have : Nonempty (Fin cs.length) := ⟨⟨0, List.length_pos_iff.2 hne⟩⟩
  have h2' : (0 : ℝ) < elasticWork el cs := by exact_mod_cast h2
  have hmem : ∀ i : Fin cs.length, cs[i] ∈ cs := fun i => List.getElem_mem _
  have hel : ∀ i : Fin cs.length, Elastic (equilibrium el d) (flexibility el)
      (γ • cs[i].1.real d) (γ • cs[i].1.s.real) :=
    fun i => (elastic_real hc (hcs _ (hmem i))).smul γ
  refine H.never_settles hk hel ?_ again hT
  refine not_melan_of_mechanism (s := fun i : Fin cs.length => cs[i].1.s.real)
    (e := fun i => (plasticOf el cs[i].2).real) (D := fun i => (plasticWork el cs[i].2 : ℝ))
    (fun i τ hτ => work_plastic_le (h0 _ (hmem i)) (hY hτ)) (v := nodal d v) ?_ ?_
  · rw [← strain_real hc]
    funext ⟨e, i⟩
    have := congrArg (Rat.cast (K := ℝ)) (h1 e i)
    rw [cast_sum_getElem] at this
    simpa [Finset.sum_apply, Field.real] using this
  · have h3 : (upperQ el cs : ℝ) * elasticWork el cs < γ * elasticWork el cs :=
      mul_lt_mul_of_pos_right hγ h2'
    rw [upperQ, Rat.cast_div, div_mul_cancel₀ _ h2'.ne', cast_sum_getElem, elasticWork,
      cast_sum_getElem] at h3
    simpa only [workOn_real] using h3

end Mechanism

end Shakedown

end Englib
