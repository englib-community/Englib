/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.StateSpace.Defs
public import Englib.Core.MatQ.Defs
public import Englib.Control.InvariantEllipsoid.Defs
public import Englib.Core.Dynamics.Lyapunov.DwellTime.Defs

/-!
# Dwell time with disturbances: a bound on the state: definitions

The definitions of `Englib.Control.InvariantEllipsoid.DwellTime` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

section Age

variable {μ : Type} [DecidableEq μ]

/-- The steps since the last switch of `s` before step `k`; before the first switch it counts
from `τ`, as if the first mode had already lasted `τ` steps. -/
def switchAge (s : Nat → μ) (τ : Nat) : Nat → Nat
  | 0 => τ
  | k + 1 => if s (k + 1) ≠ s k then 0 else switchAge s τ k + 1

end Age

end Englib

