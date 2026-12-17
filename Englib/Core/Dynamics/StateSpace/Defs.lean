/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init

/-!
# Discrete linear time-invariant systems: definitions

The system of `Englib.Core.Dynamics.StateSpace` over `Rat`, with `n` states, `m` inputs and `p`
outputs, without Mathlib, so that checkers can hold it. `DLTIQ.toDLTI` (in
`Englib.Core.Dynamics.StateSpace`) is the same system as a `StateSpace.DLTI ℚ n m p`.
-/

@[expose] public section

namespace Englib

/-- A discrete LTI system `x[k+1] = A x[k] + B u[k]`, `y[k] = C x[k] + D u[k]` over `Rat`, its
matrices as functions (the same type as Mathlib's `Matrix`). -/
structure DLTIQ (n m p : Nat) where
  /-- State matrix `n × n`. -/
  A : Fin n → Fin n → Rat
  /-- Input matrix `n × m`. -/
  B : Fin n → Fin m → Rat
  /-- Output matrix `p × n`. -/
  C : Fin p → Fin n → Rat
  /-- Feedthrough matrix `p × m`. -/
  D : Fin p → Fin m → Rat

end Englib
