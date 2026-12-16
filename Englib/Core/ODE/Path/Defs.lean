/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Trajectories drawn as curves: definitions

The definitions of `Englib.Core.ODE.Path` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ODEPath

variable {n : Nat}

/-- The bend of the parabola part of the path: `2 y0 + 2 y1 − 4 ym` (`0` when `ym` is the middle
of the line). -/
def bend (y0 ym y1 : Fin n → Rat) : Fin n → Rat := fun j => 2 * y0 j + 2 * y1 j - 4 * ym j

/-- The cubic term stays within `1/10` of 0 on the step (its true largest size is `√3/18`, about
0.096). -/
def cubMax : Rat := 1 / 10

end ODEPath

end Englib
