/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FlowNetwork.Defs

/-!
# Electric circuits: direct and alternating current: definitions

The definitions of `Englib.Electrical.Circuits.Network` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400802`
-/

@[expose] public section

namespace Englib

/-- A linear circuit with `n` nodes over `K`. -/
structure Circuit (n : Nat) (K : Type) where
  /-- Branches, each from `u` to `v`. -/
  graph : FinGraph n
  /-- Resistance of each branch. -/
  res : Fin graph.numEdges → K
  /-- Reactance: positive for a coil, negative for a capacitor. -/
  reac : Fin graph.numEdges → K
  /-- Voltage source, pushing current from `u` to `v`: real part. -/
  srcRe : Fin graph.numEdges → K
  /-- Voltage source: imaginary part. -/
  srcIm : Fin graph.numEdges → K
  /-- Current fed into each node from outside: real part. -/
  injRe : Fin n → K
  /-- Current fed into each node: imaginary part. -/
  injIm : Fin n → K

namespace Circuit

variable {n : Nat} {K : Type}

/-- Voltages of the nodes and currents of the branches. -/
structure State (C : Circuit n K) where
  /-- Voltage of each node: real part. -/
  vRe : Fin n → K
  /-- Voltage: imaginary part. -/
  vIm : Fin n → K
  /-- Current of each branch, from `u` to `v`: real part. -/
  iRe : Fin C.graph.numEdges → K
  /-- Current: imaginary part. -/
  iIm : Fin C.graph.numEdges → K

/-- Largest size of each current and voltage (peak values). -/
structure Limits (C : Circuit n Rat) where
  /-- Limit of each branch current. -/
  current : Fin C.graph.numEdges → Rat
  /-- Limit of each node voltage. -/
  voltage : Fin n → Rat

/-- Kirchhoff's and Ohm's laws, with the currents at the nodes added in one pass over the
branches. Over `Rat`, the model's `Solves` (`SolvesQ_iff`); written by hand. -/
def SolvesQ (C : Circuit n Rat) (s : C.State) : Prop :=
  C.graph.conservesBQ s.iRe C.injRe = true ∧ C.graph.conservesBQ s.iIm C.injIm = true ∧
    (∀ j, s.vRe (C.graph.edge j).u - s.vRe (C.graph.edge j).v + C.srcRe j =
      C.res j * s.iRe j - C.reac j * s.iIm j) ∧
    ∀ j, s.vIm (C.graph.edge j).u - s.vIm (C.graph.edge j).v + C.srcIm j =
      C.res j * s.iIm j + C.reac j * s.iRe j

instance (C : Circuit n Rat) (s : C.State) : Decidable (C.SolvesQ s) := by
  unfold SolvesQ; infer_instance

/-- **Exact check**: the laws hold, node `g` has voltage zero and reaches every node,
resistances are positive, limits are respected. The model's `Check`, with `SolvesQ`
(`CheckQ.toCheck`); written by hand. -/
structure CheckQ (C : Circuit n Rat) (g : Fin n) (s : C.State) (l : C.Limits) : Prop where
  /-- The laws. -/
  solves : C.SolvesQ s
  /-- Positive resistances. -/
  res_pos : ∀ j, 0 < C.res j
  /-- Connected. -/
  connected : C.graph.ConnectedFrom g
  /-- Zero voltage at the reference node. -/
  ground : s.vRe g = 0 ∧ s.vIm g = 0
  /-- Currents within the limits. -/
  current : ∀ j, 0 ≤ l.current j ∧ s.iRe j ^ 2 + s.iIm j ^ 2 ≤ l.current j ^ 2
  /-- Voltages within the limits. -/
  voltage : ∀ i, 0 ≤ l.voltage i ∧ s.vRe i ^ 2 + s.vIm i ^ 2 ≤ l.voltage i ^ 2

end Circuit

end Englib
