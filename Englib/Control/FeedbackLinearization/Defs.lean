/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.Lyapunov.Continuous.Defs
public import Englib.Core.Dynamics.StateSpace.Defs
public import Englib.Core.Dynamics.Lyapunov.SOS.Defs

/-!
# Feedback linearization: a nonlinear system made exactly linear: definitions

The definitions of `Englib.Control.FeedbackLinearization` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace MvPoly

/-- The variable `x_i` as a polynomial. -/
def var (i : Nat) : MvPoly := [(1, unitExp i 1)]

end MvPoly

open MvPoly

end Englib

