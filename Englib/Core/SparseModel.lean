/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.SparseModel.Defs
public import Englib.Core.Elementary.RatAbs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sparse models from data: a fit with few terms, and none with fewer

Given measured values `y` at `N` points and a library of `p` candidate terms (for example the
monomials `1, x, y, x², x y, …` of the measured variables), a sparse model uses few terms:
`y ≈ ∑ᵢ ξᵢ θᵢ` with most `ξᵢ = 0`. Sparse identification (as in SINDy) finds such models; this
module makes three claims about one of them checkable, for the data and the library given:

* **it fits**: at every point, the model is within the tolerance `eps` of the measured value;
* **it is irreducible**: no model made of some of its terms, without one of them, fits;
* **it is the sparsest**: no model with fewer terms fits, whatever its terms.

A model using only the terms of a set `U` cannot fit if there are weights `w` on the points,
orthogonal to every term of `U`, with `∑ w y > eps ∑ |w|` (`Problem.Excludes`, a Farkas
certificate): for a model within `eps`, `∑ w y = ∑ w (model - residual) ≤ eps ∑ |w|`. A set of
excluded sets proves the other claims when it covers the right sets of terms
(`allCovered_spec`).

## Main definitions

* `SparseModel.Problem`: values of the terms at the points, measured values, tolerance.
* `Problem.Fits ξ`: the model with coefficients `ξ` is within the tolerance at every point.
* `Problem.Excludes U w`: weights `w` prove that no model using only terms of `U` fits.
* `allCovered`: every set of at most `need` terms lies in some excluded set.

## Main statements

* `Problem.Excludes.not_fits`: **no model using only the terms of an excluded set fits**.
* `allCovered_spec`: the check of `allCovered` covers every set it should.
* `Problem.irreducible`: **a model fitting with some of the terms of `ξ` uses all of them**.
* `Problem.sparsest`: **every model that fits has at least `s` terms**.

## Implementation notes

The claims are about the data and the library given: they do not say that the model is the
physics, that the measured values (often derivatives estimated from a time series) are right,
or that the model holds away from the data. Showing that a model is the sparsest needs every
set of `s - 1` terms covered, so the certificate grows with the number of such sets; the
checker skips any part of the search whose largest set is covered.

## Tags

sparse identification, SINDy, model selection, sparsity, Farkas lemma, data fitting

## Summary

- Contents: sparse models fitted to data from a library of candidate terms
- Results: **no model using only excluded terms fits** (Farkas); **irreducible** and **sparsest**
  models, checked exactly
-/

@[expose] public section

open Finset

namespace Englib

namespace SparseModel

variable {N p : ℕ}

/-- The checker's `sumQ` is the sum. -/
theorem sumQ_eq {n : ℕ} (f : Fin n → ℚ) : sumQ f = ∑ i, f i := by
  simp only [sumQ, List.sum_ofFn]

/-- What `coveredBy` decides. -/
theorem coveredBy_iff (us : List (List (Fin p))) (s : List (Fin p)) :
    coveredBy us s = true ↔ ∃ U ∈ us, ∀ x ∈ s, x ∈ U := by
  simp [coveredBy, List.any_eq_true, List.all_eq_true]

/-- **The check of `allCovered` covers every set it should**: if it passes, every set made of
`chosen` and at most `need` distinct elements of `cand` lies in a set of `us`. -/
theorem allCovered_spec (us : List (List (Fin p))) (cand : List (Fin p)) :
    ∀ (chosen : List (Fin p)) (need : ℕ), allCovered us chosen cand need = true →
      ∀ A : List (Fin p), A.Nodup → (∀ x ∈ A, x ∈ cand) → A.length ≤ need →
        ∃ U ∈ us, (∀ x ∈ chosen, x ∈ U) ∧ ∀ x ∈ A, x ∈ U := by
  induction cand with
  | nil =>
    intro chosen need h A _ hA _
    obtain ⟨U, hU, hc⟩ := (coveredBy_iff us chosen).1 h
    refine ⟨U, hU, hc, fun x hx => absurd (hA x hx) (List.not_mem_nil)⟩
  | cons c cs ih =>
    intro chosen need h A hn hA hl
    simp only [allCovered, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with hp | ⟨h1, h2⟩
    · obtain ⟨U, hU, hc⟩ := (coveredBy_iff us _).1 hp
      exact ⟨U, hU, fun x hx => hc x (List.mem_append_left _ hx),
        fun x hx => hc x (List.mem_append_right _ (hA x hx))⟩
    · by_cases hcA : c ∈ A
      · have hpos : 0 < A.length := List.length_pos_of_mem hcA
        have hneed : need ≠ 0 := by omega
        have h2' := h2.resolve_left hneed
        obtain ⟨U, hU, hc, hA'⟩ := ih (c :: chosen) (need - 1) h2' (A.erase c)
          (hn.erase c)
          (fun x hx => by
            have hne : x ≠ c := fun e => by
              subst e; exact (hn.mem_erase_iff.1 hx).1 rfl
            have := hA x (List.mem_of_mem_erase hx)
            simpa [hne] using this)
          (by rw [List.length_erase_of_mem hcA]; omega)
        refine ⟨U, hU, fun x hx => hc x (List.mem_cons_of_mem _ hx), fun x hx => ?_⟩
        by_cases e : x = c
        · subst e; exact hc x List.mem_cons_self
        · exact hA' x (List.mem_erase_of_ne e |>.2 hx)
      · exact ih chosen need h1 A hn (fun x hx => by
          have := hA x hx
          rcases List.mem_cons.1 this with e | e
          · exact absurd (e ▸ hx) hcA
          · exact e) hl

namespace Problem

variable (P : Problem N p)

/-- The weighted values of a model, term by term. -/
theorem sum_map_value (ξ : Fin p → ℚ) (w : List (Fin N × ℚ)) :
    (w.map fun e => e.2 * P.value ξ e.1).sum =
      ∑ i, ξ i * (w.map fun e => e.2 * P.theta e.1 i).sum := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, value, sumQ_eq, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- A weighted sum of residuals within `eps` is at most `eps ∑ |w|`. -/
theorem sum_map_le (r : Fin N → ℚ) (hr : ∀ j, |r j| ≤ P.eps) (w : List (Fin N × ℚ)) :
    (w.map fun e => e.2 * r e.1).sum ≤ P.eps * (w.map fun e => e.2.abs).sum := by
  induction w with
  | nil => simp
  | cons e w ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Rat.abs_eq_abs]
    simp only [Rat.abs_eq_abs] at ih
    have : e.2 * r e.1 ≤ P.eps * |e.2| := by
      calc e.2 * r e.1 ≤ |e.2 * r e.1| := le_abs_self _
        _ = |e.2| * |r e.1| := abs_mul _ _
        _ ≤ |e.2| * P.eps := mul_le_mul_of_nonneg_left (hr _) (abs_nonneg _)
        _ = P.eps * |e.2| := mul_comm _ _
    linarith

/-- **No model using only the terms of an excluded set fits.** -/
theorem Excludes.not_fits {P : Problem N p} {U : List (Fin p)} {w : List (Fin N × ℚ)}
    (h : P.Excludes U w) {ξ : Fin p → ℚ} (hξ : ∀ i, ξ i ≠ 0 → i ∈ U) : ¬ P.Fits ξ := by
  intro hf
  have hr : ∀ j, |P.y j - P.value ξ j| ≤ P.eps := fun j => by
    rw [abs_sub_comm, ← Rat.abs_eq_abs]; exact hf j
  have h0 : (w.map fun e => e.2 * P.value ξ e.1).sum = 0 := by
    rw [P.sum_map_value]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : ξ i = 0
    · simp [hi]
    · simp [h.1 i (hξ i hi)]
  have hs : (w.map fun e => e.2 * P.y e.1).sum =
      (w.map fun e => e.2 * (P.y e.1 - P.value ξ e.1)).sum +
        (w.map fun e => e.2 * P.value ξ e.1).sum := by
    rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun e _ => by ring
  have := P.sum_map_le (fun j => P.y j - P.value ξ j) hr w
  have := h.2
  linarith

/-- Every excluded set of a list is proved by its weights. -/
def AllExclude (ex : List (List (Fin p) × List (Fin N × ℚ))) : Prop :=
  ∀ e ∈ ex, P.Excludes e.1 e.2

/-- **Irreducible**: if, for every term `k` of `ξ`, the other terms of `ξ` lie in an excluded set,
then a model that fits using only terms of `ξ` uses every one of them. -/
theorem irreducible {ex : List (List (Fin p) × List (Fin N × ℚ))} (hex : P.AllExclude ex)
    {ξ : Fin p → ℚ} (hc : ∀ k ∈ support ξ, coveredBy (ex.map Prod.fst) ((support ξ).erase k))
    {ξ' : Fin p → ℚ} (hf : P.Fits ξ') (hs : ∀ i, ξ' i ≠ 0 → ξ i ≠ 0) :
    ∀ k, ξ k ≠ 0 → ξ' k ≠ 0 := by
  intro k hk hk'
  have hmem : ∀ {i}, ξ i ≠ 0 → i ∈ support ξ := fun h => by simp [support, h]
  obtain ⟨U, hU, hcov⟩ := (coveredBy_iff _ _).1 (hc k (hmem hk))
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hU
  refine (hex e he).not_fits (ξ := ξ') (fun i hi => hcov i ?_) hf
  have hik : i ≠ k := fun h => hi (h ▸ hk')
  exact (List.mem_erase_of_ne hik).2 (hmem (hs i hi))

/-- **Sparsest**: if every set of at most `s - 1` terms lies in an excluded set, every model
that fits has at least `s` terms. -/
theorem sparsest {ex : List (List (Fin p) × List (Fin N × ℚ))} (hex : P.AllExclude ex) {s : ℕ}
    (hc : allCovered (ex.map Prod.fst) [] (List.finRange p) (s - 1) = true)
    {ξ' : Fin p → ℚ} (hf : P.Fits ξ') : s ≤ (support ξ').length := by
  by_contra hlt
  obtain ⟨U, hU, -, hA⟩ := allCovered_spec _ _ [] (s - 1) hc (support ξ')
    ((List.nodup_finRange p).filter _) (fun x _ => List.mem_finRange x) (by omega)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hU
  exact (hex e he).not_fits (fun i hi => hA i (by simp [support, hi])) hf

end Problem

/-- The number of terms of a model is the number of coefficients that are not zero. -/
theorem support_length (ξ : Fin p → ℚ) :
    (support ξ).length = (univ.filter fun i => ξ i ≠ 0).card := by
  have hn : ((List.finRange p).filter fun i => ξ i != 0).Nodup := (List.nodup_finRange p).filter _
  rw [support, ← List.toFinset_card_of_nodup hn]
  congr 1
  ext i
  simp

end SparseModel

end Englib
