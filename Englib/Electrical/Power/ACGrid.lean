/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Power.ACGrid.Defs
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Graph
public import Englib.Core.FlowNetwork
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Grids in alternating current

## Main definitions

* `ACGrid`: buses joined by lines; `ACGrid.State`: voltages; currents and powers follow.
* `ACGrid.Case`, `ACGrid.Case.Check`: exact check of powers, voltages and currents.

## Main statements

* `ACGrid.ohm`: the currents obey Ohm's law.
* `ACGrid.sum_active`, `sum_reactive`: **powers add up to what the lines take**.
* `ACGrid.loss_nonneg`: a grid never gives power by itself.
* `ACGrid.Case.ok`: what the check proves.

## Implementation notes

Steady state, balanced phases (one is enough), complex numbers as pairs. Lines have no capacitance.
The voltages of a solver are rounded, so powers are checked within a tolerance: the state is an
exact solution for powers that close to the ones asked. Stability is not checked.

## Tags

power flow, alternating current, grid

## Summary

- Contents: grids in alternating current
- Results: **powers add up to the losses**; limits

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

open Finset

namespace Englib

namespace ACGrid

variable {n : ℕ} {K : Type} [Field K]

variable (g : ACGrid n K) (s : State n K)

/-- Difference of real parts along a line. -/
def dropRe (j : Fin g.graph.numEdges) : K := s.re (g.graph.edge j).u - s.re (g.graph.edge j).v

/-- The checker's `dropReQ` (over `ℚ`, in `Defs`) is `dropRe`. -/
theorem dropReQ_eq (g : ACGrid n ℚ) (s : State n ℚ) (j : Fin g.graph.numEdges) :
    dropReQ g s j = dropRe g s j := rfl

/-- Difference of imaginary parts along a line. -/
def dropIm (j : Fin g.graph.numEdges) : K := s.im (g.graph.edge j).u - s.im (g.graph.edge j).v

/-- The checker's `dropImQ` (over `ℚ`, in `Defs`) is `dropIm`. -/
theorem dropImQ_eq (g : ACGrid n ℚ) (s : State n ℚ) (j : Fin g.graph.numEdges) :
    dropImQ g s j = dropIm g s j := rfl

/-- Squared impedance. -/
def impSq (j : Fin g.graph.numEdges) : K := g.res j ^ 2 + g.rea j ^ 2

/-- The checker's `impSqQ` (over `ℚ`, in `Defs`) is `impSq`. -/
theorem impSqQ_eq (g : ACGrid n ℚ) (j : Fin g.graph.numEdges) :
    impSqQ g j = impSq g j := rfl

/-- Current, real part. -/
def curRe (j : Fin g.graph.numEdges) : K :=
  (g.res j * g.dropRe s j + g.rea j * g.dropIm s j) / g.impSq j

/-- The checker's `curReQ` (over `ℚ`, in `Defs`) is `curRe`. -/
theorem curReQ_eq (g : ACGrid n ℚ) (s : State n ℚ) (j : Fin g.graph.numEdges) :
    curReQ g s j = curRe g s j := by simp only [curReQ, curRe, dropReQ_eq, dropImQ_eq, impSqQ_eq]

/-- Current, imaginary part. -/
def curIm (j : Fin g.graph.numEdges) : K :=
  (g.res j * g.dropIm s j - g.rea j * g.dropRe s j) / g.impSq j

/-- The checker's `curImQ` (over `ℚ`, in `Defs`) is `curIm`. -/
theorem curImQ_eq (g : ACGrid n ℚ) (s : State n ℚ) (j : Fin g.graph.numEdges) :
    curImQ g s j = curIm g s j := by simp only [curImQ, curIm, dropReQ_eq, dropImQ_eq, impSqQ_eq]

/-- **Ohm's law.** -/
theorem ohm {j : Fin g.graph.numEdges} (h : g.impSq j ≠ 0) :
    g.dropRe s j = g.res j * g.curRe s j - g.rea j * g.curIm s j ∧
      g.dropIm s j = g.res j * g.curIm s j + g.rea j * g.curRe s j := by
  unfold curRe curIm
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← sub_div, eq_div_iff h, impSq]
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff h, impSq]
    ring

/-- Active power a bus sends into the grid. -/
def active (i : Fin n) : K :=
  s.re i * g.graph.netOutflow (fun j => g.curRe s j) i + s.im i * g.graph.netOutflow
      (fun j => g.curIm s j) i

/-- The checker's `activeQ` (over `ℚ`, in `Defs`) is `active`. -/
theorem activeQ_eq (g : ACGrid n ℚ) (s : State n ℚ) (i : Fin n) :
    activeQ g s i = active g s i :=
  by simp only [activeQ, active, curReQ_eq, curImQ_eq, Englib.FinGraph.netOutflowQ_eq]

/-- Reactive power a bus sends into the grid. -/
def reactive (i : Fin n) : K :=
  s.im i * g.graph.netOutflow (fun j => g.curRe s j) i - s.re i * g.graph.netOutflow
      (fun j => g.curIm s j) i

/-- The checker's `reactiveQ` (over `ℚ`, in `Defs`) is `reactive`. -/
theorem reactiveQ_eq (g : ACGrid n ℚ) (s : State n ℚ) (i : Fin n) :
    reactiveQ g s i = reactive g s i :=
  by simp only [reactiveQ, reactive, curReQ_eq, curImQ_eq, Englib.FinGraph.netOutflowQ_eq]

/-- Squared current. -/
def curSq (j : Fin g.graph.numEdges) : K := g.curRe s j ^ 2 + g.curIm s j ^ 2

/-- The checker's `curSqQ` (over `ℚ`, in `Defs`) is `curSq`. -/
theorem curSqQ_eq (g : ACGrid n ℚ) (s : State n ℚ) (j : Fin g.graph.numEdges) :
    curSqQ g s j = curSq g s j := by simp only [curSqQ, curSq, curReQ_eq, curImQ_eq]

/-- **Active powers add up to the losses** of the lines. -/
theorem sum_active (h : ∀ j, g.impSq j ≠ 0) :
    ∑ i, g.active s i = ∑ j, g.res j * g.curSq s j := by
  unfold active
  rw [sum_add_distrib, g.graph.sum_mul_netOutflow, g.graph.sum_mul_netOutflow, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨a, b⟩ := g.ohm s (h j)
  unfold dropRe at a
  unfold dropIm at b
  rw [a, b, curSq]
  ring

/-- **Reactive powers add up** to what the lines take. -/
theorem sum_reactive (h : ∀ j, g.impSq j ≠ 0) :
    ∑ i, g.reactive s i = ∑ j, g.rea j * g.curSq s j := by
  unfold reactive
  rw [sum_sub_distrib, g.graph.sum_mul_netOutflow, g.graph.sum_mul_netOutflow, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨a, b⟩ := g.ohm s (h j)
  unfold dropRe at a
  unfold dropIm at b
  rw [a, b, curSq]
  ring

/-- **A grid never gives power by itself.** -/
theorem loss_nonneg [LinearOrder K] [IsStrictOrderedRing K] (h : ∀ j, g.impSq j ≠ 0)
    (hr : ∀ j, 0 ≤ g.res j) : 0 ≤ ∑ i, g.active s i := by
  rw [g.sum_active s h]
  exact sum_nonneg fun j _ => mul_nonneg (hr j) (by unfold curSq; positivity)

namespace Case

variable (c : Case n)

/-- The powers of a bus are the ones asked. -/
def Matches (i : Fin n) : Prop :=
  c.free i = true ∨ (|ACGrid.active c.grid c.state i - c.active i| ≤ c.tolerance ∧
    |ACGrid.reactive c.grid c.state i - c.reactive i| ≤ c.tolerance)

/-- The checker's `MatchesQ` (over `ℚ`, in `Defs`) is `Matches`. -/
theorem MatchesQ_eq (i : Fin n) :
    MatchesQ c i = Matches c i :=
  by simp only [MatchesQ, Matches, activeQ_eq, reactiveQ_eq, Rat.abs_eq_abs]

instance decidableMatches (i : Fin n) : Decidable (c.Matches i) := by
  unfold Matches; infer_instance

/-- The current of a line is within its limit. -/
def CurrentOk (j : Fin c.grid.graph.numEdges) : Prop :=
  0 ≤ c.limit j ∧ ACGrid.curSq c.grid c.state j ≤ c.limit j ^ 2

/-- The checker's `CurrentOkQ` (over `ℚ`, in `Defs`) is `CurrentOk`. -/
theorem CurrentOkQ_eq (j : Fin c.grid.graph.numEdges) :
    CurrentOkQ c j = CurrentOk c j := by simp only [CurrentOkQ, CurrentOk, curSqQ_eq]

instance decidableCurrentOk (j : Fin c.grid.graph.numEdges) : Decidable (c.CurrentOk j) := by
  unfold CurrentOk; infer_instance

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  0 ≤ c.tolerance ∧ 0 ≤ c.low ∧ 0 ≤ c.high ∧ ∀ j, 0 ≤ c.grid.res j ∧ ACGrid.impSq c.grid j ≠ 0

/-- The checker's `SoundQ` (over `ℚ`, in `Defs`) is `Sound`. -/
theorem SoundQ_eq :
    SoundQ c = Sound c := by simp only [SoundQ, Sound, impSqQ_eq]

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ (∀ i, c.Matches i) ∧ (∀ i, c.VoltageOk i) ∧ ∀ j, c.CurrentOk j

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq :
    CheckQ c = Check c := by simp only [CheckQ, Check, MatchesQ_eq, CurrentOkQ_eq, SoundQ_eq]

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **There are powers close to the ones asked that the state serves exactly**, with Ohm's law,
voltages and currents within their limits. -/
theorem ok (h : c.Check) :
    (∃ p q : Fin n → ℚ, (∀ i, c.free i = false →
        |p i - c.active i| ≤ c.tolerance ∧ |q i - c.reactive i| ≤ c.tolerance) ∧
      (∀ i, c.grid.active c.state i = p i ∧ c.grid.reactive c.state i = q i) ∧
      ∑ i, p i = ∑ j, c.grid.res j * c.grid.curSq c.state j) ∧
    (∀ i, c.VoltageOk i) ∧ ∀ j, c.CurrentOk j := by
  refine ⟨⟨c.grid.active c.state, c.grid.reactive c.state, fun i hi => ?_, fun i => ⟨rfl, rfl⟩,
    c.grid.sum_active c.state fun j => (h.1.2.2.2 j).2⟩, h.2.2.1, h.2.2.2⟩
  rcases h.2.1 i with hf | hm
  · simp [hi] at hf
  · exact hm

end Case

end ACGrid

end Englib
