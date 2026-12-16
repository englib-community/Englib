/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tri.Defs

/-!
# Proved ranges for a quantity of interest on a triangle mesh: definitions

The definitions of `Englib.Core.FiniteElement.TriGoal` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTri

namespace Mesh

variable (M : Mesh)

/-- The dual problem on the same mesh: the load is the quantity of interest (`w0`, and the load
on the slope `wx`, `wy`), the fixed sides are held at 0, `zh` is its finite element solution and
`dsx`, `dsy` its balanced flux. -/
def withDual (w0 wx wy zh dsx dsy : Nat → List (List Rat)) : Mesh :=
  { M with f := w0, fx := wx, fy := wy, uh := zh, sx := dsx, sy := dsy, g := [] }

end Mesh

namespace Sol

variable {M : Mesh}

end Sol

end HyperTri

end Englib
