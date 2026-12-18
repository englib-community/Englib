/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.PlateError
public import Englib.Core.FiniteElement.PlateGoal

/-!
# PlateError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPlateError.energy_le`.
* `Cert.VerifiedPlateGoal.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The energy of the error is at most `tol²`**: for every exact solution `u` (smooth inside
each cell, with the same value and flow on both sides of every cell edge, `u = g` on the held
sides and no flow across the insulated ones: `Hypercircle2.Plate.Sol`),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the cells of the plate. -/
theorem VerifiedPlateError.energy_le (V : VerifiedPlateError) (S : V.P.Sol) :
    ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
      (if V.P.inside i j then S.energy i j else 0) ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le (Hypercircle2.Plate.facts V.ok)).trans
    (by exact_mod_cast Hypercircle2.Plate.eta2Q_eq V.P ▸ V.bound)

/-- **The quantity of interest lies in `[lo, hi]`**: for every exact solution `u` of the plate
and every exact solution `z` of the dual plate (both smooth inside each cell and matching
across cell edges, `Hypercircle2.Plate.Sol`), `lo ≤ Σ ∫ j u ≤ hi`, the sum over the cells of
the plate. -/
theorem VerifiedPlateGoal.within (V : VerifiedPlateGoal) (S : V.P.Sol)
    (Z : (V.P.dual V.jl V.zh V.tx V.ty).Sol) :
    (V.lo : ℝ) ≤ ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
        (if V.P.inside i j then ∫ z in V.P.cell i j, Poly2.ev (V.jl i j) z * S.u i j z else 0) ∧
      ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
        (if V.P.inside i j then ∫ z in V.P.cell i j, Poly2.ev (V.jl i j) z * S.u i j z else 0) ≤
        V.hi := by
  have h := Hypercircle2.Plate.goal_le (Hypercircle2.Plate.facts V.ok)
    (Hypercircle2.Plate.facts V.okD) S Z
  set J := ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M,
    (if V.P.inside i j then ∫ z in V.P.cell i j, Poly2.ev (V.jl i j) z * S.u i j z else 0)
  set m := min (V.P.goalVal V.jl V.zh - V.lo) (V.hi - V.P.goalVal V.jl V.zh)
  have hm1 : m ≤ V.P.goalVal V.jl V.zh - V.lo := min_le_left _ _
  have hm2 : m ≤ V.hi - V.P.goalVal V.jl V.zh := min_le_right _ _
  have hlo := V.hlo
  have hbd := V.bound
  simp only [Hypercircle2.Plate.goalValQ_eq, Hypercircle2.Plate.eta2Q_eq] at hlo hbd
  have hm0 : 0 ≤ m := le_min (by linarith [hlo.1]) (by linarith [hlo.2])
  have hb : ((V.P.eta2 * (V.P.dual V.jl V.zh V.tx V.ty).eta2 : ℚ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast hbd
  push_cast at hb
  have hsq : (J - V.P.goalVal V.jl V.zh) ^ 2 ≤ (m : ℝ) ^ 2 := h.trans hb
  have m0 : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have m1 : (m : ℝ) ≤ V.P.goalVal V.jl V.zh - V.lo := by exact_mod_cast hm1
  have m2 : (m : ℝ) ≤ V.hi - V.P.goalVal V.jl V.zh := by exact_mod_cast hm2
  have up : J - V.P.goalVal V.jl V.zh ≤ m := by nlinarith
  have dn : -(m : ℝ) ≤ J - V.P.goalVal V.jl V.zh := by nlinarith
  constructor <;> linarith

end Englib.Cert
