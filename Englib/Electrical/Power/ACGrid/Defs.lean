/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Graph
public import Englib.Core.FlowNetwork.Defs

/-!
# Grids in alternating current: definitions

The definitions of `Englib.Electrical.Power.ACGrid` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

namespace Englib

namespace ACGrid

/-- Voltages of the buses: real and imaginary parts. -/
structure State (n : Nat) (K : Type) where
  /-- Real part. -/
  re : Fin n → K
  /-- Imaginary part. -/
  im : Fin n → K

end ACGrid

end Englib

namespace Englib

/-- Grid in alternating current: buses `0 .. n-1`, lines with resistance and reactance. -/
structure ACGrid (n : Nat) (K : Type) where
  /-- Buses and lines. -/
  graph : FinGraph n
  /-- Resistance of each line. -/
  res : Fin graph.numEdges → K
  /-- Reactance of each line. -/
  rea : Fin graph.numEdges → K

end Englib

namespace Englib

namespace ACGrid

variable {n : Nat}

variable (g : ACGrid n Rat) (s : State n Rat)

/-- What is asked of a grid, and its state. -/
structure Case (n : Nat) where
  /-- The grid. -/
  grid : ACGrid n Rat
  /-- Voltages. -/
  state : State n Rat
  /-- Active power asked at each bus (sent is positive). -/
  active : Fin n → Rat
  /-- Reactive power asked at each bus. -/
  reactive : Fin n → Rat
  /-- Buses whose power is free (the others must match). -/
  free : Fin n → Bool
  /-- Largest error of a power. -/
  tolerance : Rat
  /-- Lowest voltage. -/
  low : Rat
  /-- Highest voltage. -/
  high : Rat
  /-- Largest current of each line. -/
  limit : Fin grid.graph.numEdges → Rat

namespace Case

variable (c : Case n)

/-- The voltage of a bus is within its limits. -/
def VoltageOk (i : Fin n) : Prop :=
  c.low ^ 2 ≤ c.state.re i ^ 2 + c.state.im i ^ 2 ∧
    c.state.re i ^ 2 + c.state.im i ^ 2 ≤ c.high ^ 2

instance decidableVoltageOk (i : Fin n) : Decidable (c.VoltageOk i) := by
  unfold VoltageOk; infer_instance

variable {c}

end Case

end ACGrid

end Englib

namespace Englib

namespace ACGrid

variable {n : Nat}

variable (g : ACGrid n Rat) (s : State n Rat)

/-- Difference of real parts along a line. Over `Rat`, the model's `dropRe` (`dropReQ_eq`). -/
def dropReQ (j : Fin g.graph.numEdges) : Rat := s.re (g.graph.edge j).u - s.re (g.graph.edge j).v

/-- Difference of imaginary parts along a line. Over `Rat`, the model's `dropIm` (`dropImQ_eq`). -/
def dropImQ (j : Fin g.graph.numEdges) : Rat := s.im (g.graph.edge j).u - s.im (g.graph.edge j).v

/-- Squared impedance. Over `Rat`, the model's `impSq` (`impSqQ_eq`). -/
def impSqQ (j : Fin g.graph.numEdges) : Rat := g.res j ^ 2 + g.rea j ^ 2

/-- Current, real part. Over `Rat`, the model's `curRe` (`curReQ_eq`). -/
def curReQ (j : Fin g.graph.numEdges) : Rat :=
  (g.res j * g.dropReQ s j + g.rea j * g.dropImQ s j) / g.impSqQ j

/-- Current, imaginary part. Over `Rat`, the model's `curIm` (`curImQ_eq`). -/
def curImQ (j : Fin g.graph.numEdges) : Rat :=
  (g.res j * g.dropImQ s j - g.rea j * g.dropReQ s j) / g.impSqQ j

/-- Active power a bus sends into the grid. Over `Rat`, the model's `active` (`activeQ_eq`). -/
def activeQ (i : Fin n) : Rat :=
  s.re i * g.graph.netOutflowQ (fun j => g.curReQ s j) i + s.im i * g.graph.netOutflowQ
      (fun j => g.curImQ s j) i

/-- Reactive power a bus sends into the grid.
Over `Rat`, the model's `reactive` (`reactiveQ_eq`). -/
def reactiveQ (i : Fin n) : Rat :=
  s.im i * g.graph.netOutflowQ (fun j => g.curReQ s j) i - s.re i * g.graph.netOutflowQ
      (fun j => g.curImQ s j) i

/-- Squared current. Over `Rat`, the model's `curSq` (`curSqQ_eq`). -/
def curSqQ (j : Fin g.graph.numEdges) : Rat := g.curReQ s j ^ 2 + g.curImQ s j ^ 2

namespace Case

variable (c : Case n)

/-- The powers of a bus are the ones asked. Over `Rat`, the model's `Matches` (`MatchesQ_eq`). -/
def MatchesQ (i : Fin n) : Prop :=
  c.free i = true ∨ ((ACGrid.activeQ c.grid c.state i - c.active i).abs ≤ c.tolerance ∧
    (ACGrid.reactiveQ c.grid c.state i - c.reactive i).abs ≤ c.tolerance)

instance decidableMatchesQ (i : Fin n) : Decidable (c.MatchesQ i) := by
  unfold MatchesQ; infer_instance

/-- The current of a line is within its limit.
Over `Rat`, the model's `CurrentOk` (`CurrentOkQ_eq`). -/
def CurrentOkQ (j : Fin c.grid.graph.numEdges) : Prop :=
  0 ≤ c.limit j ∧ ACGrid.curSqQ c.grid c.state j ≤ c.limit j ^ 2

instance decidableCurrentOkQ (j : Fin c.grid.graph.numEdges) : Decidable (c.CurrentOkQ j) := by
  unfold CurrentOkQ; infer_instance

/-- The inputs are in their meaning. Over `Rat`, the model's `Sound` (`SoundQ_eq`). -/
def SoundQ : Prop :=
  0 ≤ c.tolerance ∧ 0 ≤ c.low ∧ 0 ≤ c.high ∧ ∀ j, 0 ≤ c.grid.res j ∧ ACGrid.impSqQ c.grid j ≠ 0

instance decidableSoundQ : Decidable c.SoundQ := by unfold SoundQ; infer_instance

/-- **Exact check.** Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop :=
  c.SoundQ ∧ (∀ i, c.MatchesQ i) ∧ (∀ i, c.VoltageOk i) ∧ ∀ j, c.CurrentOkQ j

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ; infer_instance

variable {c}

end Case

end ACGrid

end Englib
