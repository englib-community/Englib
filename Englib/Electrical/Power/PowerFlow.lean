/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Power.PowerFlow.Defs
public import Englib.Core.Equations.Krawczyk
public import Englib.Electrical.Power.ACGrid

/-!
# AC power flow: a true solution exists, and only one, near the solver's

A power-flow program finds bus voltages for which the grid takes and gives the powers asked.
It stops when the mismatch is small, so its voltages are not an exact solution, and a small
mismatch alone does not show that an exact solution exists nearby, nor that it is the only one
there. This module turns the power-flow equations of a grid (`ACGrid`, lines with resistance
and reactance) into formulas (`Formula`), so that the Krawczyk test
(`Englib.Core.Equations.Krawczyk`) can prove, for a box of voltages around the program's answer:
**for every load in its range, exactly one set of voltages in the box solves the equations.**

Each bus `i` has two unknowns, the real and imaginary parts of its voltage, and two equations
according to its kind:

* `slack`: the voltage is given, `re = s₁`, `im = s₂`;
* `pq` (a load or a generator with fixed powers): `active = s₁`, `reactive = s₂`;
* `pv` (a generator holding its voltage): `active = s₁`, `re² + im² = s₂`.

The given values `s₁`, `s₂` are parameters with ranges, so one certificate covers every load
in a range. `active` and `reactive` are those of `ACGrid` (the power a bus sends into the
grid), so the claim is about the same model as the `ac-grid` check.

## Main definitions

* `PowerFlow.BusKind`: `slack`, `pq` or `pv`.
* `PowerFlow.equations g kind`: the `2n` equations of the grid `g`, as formulas; unknowns
  `0 … n − 1` are the real parts, `n … 2n − 1` the imaginary parts, and inputs `2n + 2i` and
  `2n + 2i + 1` the given values of bus `i`.
* `PowerFlow.Solves`: the power-flow equations, stated with `ACGrid.active` and
  `ACGrid.reactive`.

## Main statements

* `PowerFlow.eval_activeF`, `PowerFlow.eval_reactiveF`: the formulas are the powers of the
  model.
* `PowerFlow.existsUnique_of_check`: if the Krawczyk test passes, then for every given values
  in their ranges, exactly one voltage vector in the box solves the power-flow equations.

## Implementation notes

Steady state, balanced phases, lines without capacitance, as in `ACGrid`. The limits of the
generators (reactive power of a `pv` bus) are not modelled: when a generator would exceed them,
its bus changes kind, and that is another certificate. Stability is not checked.

## Tags

power flow, load flow, Krawczyk, existence, uniqueness

## Summary

- Contents: the AC power-flow equations of a grid as formulas: slack, PQ and PV buses, loads
  given as ranges
- Results: **for every load in its range, exactly one set of voltages in the box solves the
  equations** (Krawczyk test); the formulas are the powers of `ACGrid`

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

open Finset

namespace Englib

namespace PowerFlow

/-- The value of a sum of formulas is the sum of their values. -/
theorem eval_sumF (x : ℕ → ℝ) : ∀ l : List Formula, (sumF l).eval x = (l.map (·.eval x)).sum
  | [] => by simp [sumF, Formula.eval]
  | a :: l => by simp [sumF, Formula.eval, eval_sumF x l]

variable {n : ℕ}

variable (g : ACGrid n ℚ)

/-- The real part of the current of line `j`, as a formula:
`(r / z²) (re_u − re_v) + (x / z²) (im_u − im_v)`. -/
def curReF (j : Fin g.graph.numEdges) : Formula :=
  .add (.mul (.const (g.res j / g.impSq j)) (dReF g j))
    (.mul (.const (g.rea j / g.impSq j)) (dImF g j))

/-- The checker's `curReFQ` (over `ℚ`, in `Defs`) is `curReF`. -/
theorem curReFQ_eq (j : Fin g.graph.numEdges) :
    curReFQ g j = curReF g j := by simp only [curReFQ, curReF, Englib.ACGrid.impSqQ_eq]

/-- The imaginary part of the current of line `j`, as a formula:
`(r / z²) (im_u − im_v) − (x / z²) (re_u − re_v)`. -/
def curImF (j : Fin g.graph.numEdges) : Formula :=
  .sub (.mul (.const (g.res j / g.impSq j)) (dImF g j))
    (.mul (.const (g.rea j / g.impSq j)) (dReF g j))

/-- The checker's `curImFQ` (over `ℚ`, in `Defs`) is `curImF`. -/
theorem curImFQ_eq (j : Fin g.graph.numEdges) :
    curImFQ g j = curImF g j := by simp only [curImFQ, curImF, Englib.ACGrid.impSqQ_eq]

/-- The active power bus `i` sends into the grid, as a formula. -/
def activeF (i : Fin n) : Formula :=
  .add (.mul (reF i) (netF g (curReF g) i)) (.mul (imF i) (netF g (curImF g) i))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `activeFQ` (over `ℚ`, in `Defs`) is `activeF`. -/
theorem activeFQ_eq (i : Fin n) :
    activeFQ g i = activeF g i := by
  simp only [activeFQ, activeF, (by ext; simp only [curReFQ_eq] : @curReFQ = @curReF),
      (by ext; simp only [curImFQ_eq] : @curImFQ = @curImF)]

/-- The reactive power bus `i` sends into the grid, as a formula. -/
def reactiveF (i : Fin n) : Formula :=
  .sub (.mul (imF i) (netF g (curReF g) i)) (.mul (reF i) (netF g (curImF g) i))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `reactiveFQ` (over `ℚ`, in `Defs`) is `reactiveF`. -/
theorem reactiveFQ_eq (i : Fin n) :
    reactiveFQ g i = reactiveF g i := by
  simp only [reactiveFQ, reactiveF, (by ext; simp only [curReFQ_eq] : @curReFQ = @curReF),
      (by ext; simp only [curImFQ_eq] : @curImFQ = @curImF)]

/-- The first equation of bus `i`: `re = s₁` (slack) or `active = s₁`. -/
def eq₁ (kind : Fin n → BusKind) (i : Fin n) : Formula :=
  match kind i with
  | .slack => .sub (reF i) (.var (spec₁ i))
  | _ => .sub (activeF g i) (.var (spec₁ i))

/-- The checker's `eq₁Q` (over `ℚ`, in `Defs`) is `eq₁`. -/
theorem eq₁Q_eq (kind : Fin n → BusKind) (i : Fin n) :
    eq₁Q g kind i = eq₁ g kind i := by simp only [eq₁Q, eq₁, activeFQ_eq]; rfl

/-- The second equation of bus `i`: `im = s₂` (slack), `reactive = s₂` (pq) or
`re² + im² = s₂` (pv). -/
def eq₂ (kind : Fin n → BusKind) (i : Fin n) : Formula :=
  match kind i with
  | .slack => .sub (imF i) (.var (spec₂ i))
  | .pq => .sub (reactiveF g i) (.var (spec₂ i))
  | .pv => .sub (.add (.pow (reF i) 2) (.pow (imF i) 2)) (.var (spec₂ i))

/-- The checker's `eq₂Q` (over `ℚ`, in `Defs`) is `eq₂`. -/
theorem eq₂Q_eq (kind : Fin n → BusKind) (i : Fin n) :
    eq₂Q g kind i = eq₂ g kind i := by simp only [eq₂Q, eq₂, reactiveFQ_eq]; rfl

/-- The `2n` equations: the first equation of each bus, then the second. -/
def equations (kind : Fin n → BusKind) (k : Fin (2 * n)) : Formula :=
  if h : k.val < n then eq₁ g kind ⟨k, h⟩ else eq₂ g kind ⟨k - n, by omega⟩

/-- The checker's `equationsQ` (over `ℚ`, in `Defs`) is `equations`. -/
theorem equationsQ_eq (kind : Fin n → BusKind) (k : Fin (2 * n)) :
    equationsQ g kind k = equations g kind k :=
  by simp only [equationsQ, equations, eq₁Q_eq, eq₂Q_eq]

/-- The grid with its resistances and reactances read as real numbers. -/
def toReal : ACGrid n ℝ := ⟨g.graph, fun j => g.res j, fun j => g.rea j⟩

/-- The voltages given by the unknowns `x`: real parts first, then imaginary parts. -/
def stateOf (x : Fin (2 * n) → ℝ) : ACGrid.State n ℝ :=
  ⟨fun i => x ⟨i, by omega⟩, fun i => x ⟨n + i, by omega⟩⟩

variable {g}

section Eval

variable (x : Fin (2 * n) → ℝ) (p : ℕ → ℝ)

lemma eval_reF (i : Fin n) :
    (reF i).eval (Krawczyk.System.pt x p) = (stateOf x).re i := by
  simp [reF, Formula.eval, Krawczyk.System.pt, stateOf, show (i : ℕ) < 2 * n by omega]

lemma eval_imF (i : Fin n) :
    (imF i).eval (Krawczyk.System.pt x p) = (stateOf x).im i := by
  simp [imF, Formula.eval, Krawczyk.System.pt, stateOf, show n + (i : ℕ) < 2 * n by omega]

lemma eval_curReF (j : Fin g.graph.numEdges) :
    (curReF g j).eval (Krawczyk.System.pt x p) = (toReal g).curRe (stateOf x) j := by
  simp only [curReF, dReF, dImF, Formula.eval, eval_reF, eval_imF, ACGrid.curRe, ACGrid.dropRe,
    ACGrid.dropIm, ACGrid.impSq, toReal]
  push_cast
  ring

lemma eval_curImF (j : Fin g.graph.numEdges) :
    (curImF g j).eval (Krawczyk.System.pt x p) = (toReal g).curIm (stateOf x) j := by
  simp only [curImF, dReF, dImF, Formula.eval, eval_reF, eval_imF, ACGrid.curIm, ACGrid.dropRe,
    ACGrid.dropIm, ACGrid.impSq, toReal]
  push_cast
  ring

lemma eval_netF {q : Fin g.graph.numEdges → Formula} {v : Fin g.graph.numEdges → ℝ}
    (hq : ∀ j, (q j).eval (Krawczyk.System.pt x p) = v j) (i : Fin n) :
    (netF g q i).eval (Krawczyk.System.pt x p) = (toReal g).graph.netOutflow v i := by
  rw [netF, eval_sumF, List.map_map]
  simp only [FinGraph.netOutflow]
  rw [← List.sum_ofFn]
  congr 1
  rw [List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, toReal]
  by_cases h1 : (g.graph.edge j).u = i <;> by_cases h2 : (g.graph.edge j).v = i <;>
    simp only [h1, h2, ↓reduceIte, Formula.eval, hq, Rat.cast_zero]

/-- **The formula of active power is the active power of the model.** -/
theorem eval_activeF (i : Fin n) :
    (activeF g i).eval (Krawczyk.System.pt x p) = (toReal g).active (stateOf x) i := by
  simp only [activeF, Formula.eval, eval_reF, eval_imF, eval_netF x p (eval_curReF x p),
    eval_netF x p (eval_curImF x p), ACGrid.active]

/-- **The formula of reactive power is the reactive power of the model.** -/
theorem eval_reactiveF (i : Fin n) :
    (reactiveF g i).eval (Krawczyk.System.pt x p) = (toReal g).reactive (stateOf x) i := by
  simp only [reactiveF, Formula.eval, eval_reF, eval_imF, eval_netF x p (eval_curReF x p),
    eval_netF x p (eval_curImF x p), ACGrid.reactive]

end Eval

/-- The power-flow equations of bus `i` for the voltages `s` and the given values `s₁`, `s₂`. -/
def BusSolves (g : ACGrid n ℚ) (k : BusKind) (s : ACGrid.State n ℝ) (i : Fin n) (s₁ s₂ : ℝ) :
    Prop :=
  match k with
  | .slack => s.re i = s₁ ∧ s.im i = s₂
  | .pq => (toReal g).active s i = s₁ ∧ (toReal g).reactive s i = s₂
  | .pv => (toReal g).active s i = s₁ ∧ s.re i ^ 2 + s.im i ^ 2 = s₂

/-- The power-flow equations of every bus, the given values being inputs `2n + 2i` and
`2n + 2i + 1` of `p`. -/
def Solves (g : ACGrid n ℚ) (kind : Fin n → BusKind) (s : ACGrid.State n ℝ) (p : ℕ → ℝ) :
    Prop :=
  ∀ i, BusSolves g (kind i) s i (p (spec₁ i)) (p (spec₂ i))

lemma pt_spec {x : Fin (2 * n) → ℝ} {p : ℕ → ℝ} (i : Fin n) :
    Krawczyk.System.pt x p (spec₁ i) = p (spec₁ i) ∧
      Krawczyk.System.pt x p (spec₂ i) = p (spec₂ i) := by
  have h1 : ¬ (2 * n + 2 * (i : ℕ) < 2 * n) := by omega
  have h2 : ¬ (2 * n + 2 * (i : ℕ) + 1 < 2 * n) := by omega
  simp [Krawczyk.System.pt, spec₁, spec₂, h1, h2]

/-- **The formulas vanish exactly when the power-flow equations hold.** -/
theorem equations_zero_iff (kind : Fin n → BusKind) (x : Fin (2 * n) → ℝ) (p : ℕ → ℝ) :
    (∀ k, (equations g kind k).eval (Krawczyk.System.pt x p) = 0) ↔
      Solves g kind (stateOf x) p := by
  have h₁ : ∀ i : Fin n, (eq₁ g kind i).eval (Krawczyk.System.pt x p) = 0 ↔
      (match kind i with
        | .slack => (stateOf x).re i = p (spec₁ i)
        | _ => (toReal g).active (stateOf x) i = p (spec₁ i)) := fun i => by
    unfold eq₁
    rcases kind i <;>
      simp [Formula.eval, eval_reF, eval_activeF, (pt_spec (x := x) (p := p) i).1, sub_eq_zero]
  have h₂ : ∀ i : Fin n, (eq₂ g kind i).eval (Krawczyk.System.pt x p) = 0 ↔
      (match kind i with
        | .slack => (stateOf x).im i = p (spec₂ i)
        | .pq => (toReal g).reactive (stateOf x) i = p (spec₂ i)
        | .pv => (stateOf x).re i ^ 2 + (stateOf x).im i ^ 2 = p (spec₂ i)) := fun i => by
    unfold eq₂
    rcases kind i <;>
      simp [Formula.eval, eval_reF, eval_imF, eval_reactiveF,
        (pt_spec (x := x) (p := p) i).2, sub_eq_zero]
  constructor
  · intro h i
    have a := (h₁ i).1 (by simpa [equations, i.isLt] using h ⟨i, by omega⟩)
    have b := (h₂ i).1 (by
      have := h ⟨n + i, by omega⟩
      simpa [equations, show ¬ (n + (i : ℕ) < n) by omega] using this)
    unfold BusSolves
    rcases hk : kind i <;> simp only [hk] at a b <;> exact ⟨a, b⟩
  · intro h k
    have hi := h
    unfold equations
    split_ifs with hk
    · refine (h₁ ⟨k, hk⟩).2 ?_
      have := hi ⟨k, hk⟩
      unfold BusSolves at this
      rcases hb : kind ⟨k, hk⟩ <;> simp only [hb] at this ⊢ <;> exact this.1
    · refine (h₂ ⟨k - n, by omega⟩).2 ?_
      have := hi ⟨k - n, by omega⟩
      unfold BusSolves at this
      rcases hb : kind ⟨k - n, by omega⟩ <;> simp only [hb] at this ⊢ <;> exact this.2

/-- **A true solution exists in the box, and only one, for every given values in their
ranges**: if the Krawczyk test passes for the equations of the grid, then for every `p` whose
given values lie in their ranges, exactly one voltage vector in the box solves the power-flow
equations. -/
theorem existsUnique_of_check {kind : Fin n → BusKind} {sys : Krawczyk.System (2 * n)}
    (hF : sys.F = equations g kind) (h : sys.check = true) {p : ℕ → ℝ} (hp : sys.InP p) :
    ∃! x : Fin (2 * n) → ℝ, sys.InX x ∧ Solves g kind (stateOf x) p := by
  obtain ⟨x, ⟨hx, he⟩, hu⟩ := sys.existsUnique_of_check h hp
  refine ⟨x, ⟨hx, (equations_zero_iff kind x p).1 (by simpa [hF] using he)⟩, ?_⟩
  rintro y ⟨hy, hs⟩
  exact hu y ⟨hy, by simpa [hF] using (equations_zero_iff kind y p).2 hs⟩

end PowerFlow

end Englib
