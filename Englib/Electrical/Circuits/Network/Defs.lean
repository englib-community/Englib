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

end Circuit

end Englib

