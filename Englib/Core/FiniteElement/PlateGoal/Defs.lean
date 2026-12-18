/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Plate.Defs

/-!
# A guaranteed range for a quantity of interest on a plate: definitions

The definitions of `Englib.Core.FiniteElement.PlateGoal` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Hypercircle2

open Poly2

namespace Plate

variable {P : Plate}

/-- The dual plate: the same grid, materials and edges as `P`, the weight `jl` as its load, its
held edges at 0, its finite element solution `zh` and its balanced flux `(tx, ty)`. -/
def dual (P : Plate) (jl zh tx ty : Nat → Nat → List (List Rat)) : Plate :=
  { P with f := jl, uh := zh, sx := tx, sy := ty, g := [] }

/-- The integrand of `J_h` on cell `(i, j)`, as a polynomial:
`j u_h + f z_h − a ∇z_h · ∇u_h − c z_h u_h`. -/
def goalPoly (P : Plate) (jl zh : Nat → Nat → List (List Rat)) (i j : Nat) : List (List Rat) :=
  add (add (mul (jl i j) (P.uh i j)) (mul (P.f i j) (zh i j)))
    (smul (-1) (add (smul (P.a i j) (add (mul (dx (zh i j)) (dx (P.uh i j)))
      (mul (dy (zh i j)) (dy (P.uh i j))))) (smul (P.c i j) (mul (zh i j) (P.uh i j)))))

/-- **The computed value `J_h`**, exactly. Over `Rat`, the model's `goalVal` (`goalValQ_eq`). -/
def goalValQ (P : Plate) (jl zh : Nat → Nat → List (List Rat)) : Rat :=
  (List.ofFn fun i : Fin P.N => (List.ofFn fun j : Fin P.M =>
    if P.inside i j then
      intRect (P.goalPoly jl zh i j) (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1))
    else 0).sum).sum

variable {jl zh tx ty : Nat → Nat → List (List Rat)}

variable {i j : Nat}

end Plate

end Hypercircle2

end Englib

