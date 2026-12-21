/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.VarietyReduction.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Variety reduction: fewer part types, at a proved cost

A warehouse keeps 200 kinds of bolts, a site orders 12 rebar diameters, a building uses 30 steel
profiles. Often 20 kinds, 5 diameters or 8 profiles would do: a stronger or larger part
replaces several weaker ones, at a small extra cost for the parts, while stocking, ordering and
handling become simpler. This module states the problem and proves the bound that makes a
choice checkable: **no choice of at most `K` types costs less than a bound computed from
prices**, however the choice was found (by hand, a greedy rule, a sparse relaxation or a
mixed-integer solver).

Each use `i` of a part needs `qty i` parts and has needs, one per rule: a type may serve it if
it meets every rule (`Relation`): at least the need (strength, area, grade), at most it (a length
that must fit), or exactly it (a thread, a hole). Each type has a cost per part and a cost of
being kept at all.

## Main definitions

* `VarietyReduction.Problem`: uses, rules, candidate types and their costs.
* `Problem.Allowed i t`: type `t` meets every rule of use `i`.
* `Problem.Feasible K chosen assign`: at most `K` types kept, each use served by a kept type
  that may serve it. `Problem.cost`: the parts plus the cost of every type kept.
* `Problem.DualOK v λ`: prices of the uses and of a type (dual of the linear relaxation).
  `Problem.lower K v λ = ∑ v - K λ`.

## Main statements

* `Problem.Feasible.served`: **every use gets a kept type that meets all its rules**.
* `Problem.lower_le_cost`: **every choice of at most `K` types costs at least `lower`**
  (weak duality, for integer choices directly).
* `Problem.near_optimal`: a choice that costs at most `lower + ε` is within `ε` of the cheapest
  choice of at most `K` types.
* `Problem.partsCost_light_le`: the lightest design costs no more in parts than any assignment
  that serves every use, so `WithinTolQ` bounds the extra cost over the cheapest parts.

## Implementation notes

Only the rules given are checked: that a stronger part may replace a weaker one in a given use
(fit, weight, stiffness, corrosion, the structure's own check) is evidence, or a separate
certificate. The cost of keeping a type is the user's estimate; that fewer types mean fewer
mistakes or faster work is not proved here. The bound uses `excess v i t = max 0 (v i - qty i
unit t)` for the dual variables of the link between a use and a type, so the prices of the uses
and one number `λ` are the whole dual certificate.

## Tags

variety reduction, standardization, assortment problem, part rationalization, catalog,
weak duality, facility location

## Summary

- Contents: choosing few part types (bolts, profiles, bar sizes) to serve many uses
- Results: **every use is served by a part meeting its rules**; **no choice of at most `K`
  types is cheaper than a bound from prices**
-/

@[expose] public section

open Finset

namespace Englib

namespace VarietyReduction

variable {d T r : ℕ}

/-- The checker's `sumQ` is the sum. -/
theorem sumQ_eq {n : ℕ} (f : Fin n → ℚ) : sumQ f = ∑ i, f i := by
  simp only [sumQ, List.sum_ofFn]

/-- The checker's `count` is the number of types kept. -/
theorem count_eq (chosen : Fin T → Bool) : count chosen = (univ.filter fun t => chosen t).card := by
  simp only [count, List.sum_ofFn, card_filter]

namespace Problem

variable (P : Problem d T r)

/-- **Every use gets a kept type that meets all its rules.** -/
theorem Feasible.served {P : Problem d T r} {K : ℕ} {chosen : Fin T → Bool}
    {assign : Fin d → Fin T} (h : P.Feasible K chosen assign) (i : Fin d) (k : Fin r) :
    chosen (assign i) = true ∧ (P.rel k).Holds (P.value (assign i) k) (P.need i k) :=
  ⟨(h.1 i).1, (h.1 i).2 k⟩

/-- At most `K` types are kept. -/
theorem Feasible.card_le {P : Problem d T r} {K : ℕ} {chosen : Fin T → Bool}
    {assign : Fin d → Fin T} (h : P.Feasible K chosen assign) :
    (univ.filter fun t => chosen t).card ≤ K := count_eq chosen ▸ h.2

/-- The excess is never negative. -/
theorem excess_nonneg (v : Fin d → ℚ) (i : Fin d) (t : Fin T) : 0 ≤ P.excess v i t := by
  unfold excess
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- A price is at most the cost of a part of a type that may serve the use, plus its excess. -/
theorem le_unit_add_excess (v : Fin d → ℚ) {i : Fin d} {t : Fin T} (h : P.Allowed i t) :
    v i ≤ P.qty i * P.unit t + P.excess v i t := by
  simp only [excess, h, ↓reduceIte]
  linarith [le_max_right 0 (v i - P.qty i * P.unit t)]

/-- **Every choice of at most `K` types costs at least `lower`** (weak duality). -/
theorem lower_le_cost {K : ℕ} {v : Fin d → ℚ} {lam : ℚ} (hd : P.DualOK v lam)
    {chosen : Fin T → Bool} {assign : Fin d → Fin T} (h : P.Feasible K chosen assign) :
    lower K v lam ≤ P.cost chosen assign := by
  set S := univ.filter fun t => chosen t
  have hS : ∀ i ∈ (univ : Finset (Fin d)), assign i ∈ S := fun i _ => by
    simp [S, (h.1 i).1]
  -- the prices are paid by the parts and the excess of the type each use gets
  have h1 : ∑ i, v i ≤ ∑ i, P.qty i * P.unit (assign i) + ∑ i, P.excess v i (assign i) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => P.le_unit_add_excess v (h.1 i).2
  -- the excess is collected type by type
  have h2 : ∑ i, P.excess v i (assign i) ≤ ∑ t ∈ S, (P.fixed t + lam) := by
    rw [← sum_fiberwise_of_maps_to hS]
    refine sum_le_sum fun t _ => ?_
    calc ∑ i ∈ univ.filter (fun i => assign i = t), P.excess v i (assign i)
        = ∑ i ∈ univ.filter (fun i => assign i = t), P.excess v i t :=
          sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
      _ ≤ ∑ i, P.excess v i t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun i _ _ => P.excess_nonneg v i t
      _ = sumQ (fun i => P.excess v i t) := (sumQ_eq _).symm
      _ ≤ P.fixed t + lam := hd.2 t
  have h3 : ∑ t ∈ S, (P.fixed t + lam) ≤
      ∑ t, (if chosen t then P.fixed t else 0) + K * lam := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
    have hc : (S.card : ℚ) ≤ K := by exact_mod_cast h.card_le
    have := mul_le_mul_of_nonneg_right hc hd.1
    linarith
  simp only [lower, cost, sumQ_eq]
  linarith

/-- **Near optimal**: if a choice costs at most `lower + ε`, no choice of at most `K` types is
cheaper than it by more than `ε`. -/
theorem near_optimal {K : ℕ} {v : Fin d → ℚ} {lam ε : ℚ} (hd : P.DualOK v lam)
    {chosen : Fin T → Bool} {assign : Fin d → Fin T}
    (hgap : P.cost chosen assign ≤ lower K v lam + ε) {chosen' : Fin T → Bool}
    {assign' : Fin d → Fin T} (h' : P.Feasible K chosen' assign') :
    P.cost chosen assign ≤ P.cost chosen' assign' + ε := by
  have := P.lower_le_cost hd h'
  linarith

/-- **The lightest design is the cheapest in parts**: with quantities not negative, every
assignment of allowed types costs at least as much in parts as the lightest one. -/
theorem partsCost_light_le {light : Fin d → Fin T} (hl : P.LightestQ light)
    (hq : ∀ i, 0 ≤ P.qty i) {assign : Fin d → Fin T} (ha : ∀ i, P.Allowed i (assign i)) :
    P.partsCost light ≤ P.partsCost assign := by
  simp only [partsCost, sumQ_eq]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((hl i).2 (assign i) (ha i)) (hq i)

end Problem

end VarietyReduction

end Englib
