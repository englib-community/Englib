/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tri.Defs
public import Englib.Core.FiniteElement.SecantLaw.Defs

/-!
# Finite elements with a saturating material on triangles: definitions

The definitions of `Englib.Core.FiniteElement.TriLaw` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace HyperTri

/-- A finite element result with linear triangles for `−div (ν(|∇u|²) ∇u − F) = f`, a model whose
coefficient depends on the slope of the solution. On triangle `k` the solution is
`u_h = c0 + qx x + qy y`. -/
structure LawMesh where
  /-- Number of triangles. -/
  n : Nat
  /-- Corner `i` of triangle `k`. -/
  p : Nat → Nat → Rat × Rat
  /-- The material, per triangle. -/
  law : Nat → SecantLaw
  /-- How fast the flux changes, at least, seen from the computed slope; per triangle. -/
  m : Nat → Rat
  /-- Source `f`, per triangle (for a magnetic field, the current density). -/
  f : Nat → Rat
  /-- The approximate solution: its value at the origin, continued from triangle `k`. -/
  c0 : Nat → Rat
  /-- The slope of the approximate solution along `x`, per triangle. -/
  qx : Nat → Rat
  /-- The slope of the approximate solution along `y`, per triangle. -/
  qy : Nat → Rat
  /-- A load on the slope, part along `x`, per triangle (for a magnetic field, a magnet). -/
  Fx : Nat → Rat
  /-- A load on the slope, part along `y`, per triangle. -/
  Fy : Nat → Rat
  /-- The balanced flux less the load on the slope, part along `x`. -/
  rx : Nat → List (List Rat)
  /-- The balanced flux less the load on the slope, part along `y`. -/
  ry : Nat → List (List Rat)
  /-- The value `g` on the fixed sides. -/
  g : List (List Rat)
  /-- The other side, for a shared side: (triangle, side). -/
  nbr : Nat → Nat → Nat × Nat
  /-- Kind of side: 0 shared, 1 insulated, 2 fixed. -/
  kind : Nat → Nat → Nat

namespace LawMesh

variable (L : LawMesh)

/-- `|∇u_h|²` on triangle `k`. -/
def sq (k : Nat) : Rat := L.qx k * L.qx k + L.qy k * L.qy k

/-- The coefficient at the computed slope, on triangle `k`. -/
def nu (k : Nat) : Rat := (L.law k).val (L.sq k)

/-- The load on the slope of the equivalent linear problem, part along `x`: what the flux is at the
computed slope, less than the one of a material with the constant coefficient `m`. -/
def lx (k : Nat) : Rat := L.Fx k + (L.m k - L.nu k) * L.qx k

/-- The load on the slope of the equivalent linear problem, part along `y`. -/
def ly (k : Nat) : Rat := L.Fy k + (L.m k - L.nu k) * L.qy k

/-- The linear problem with the coefficient `m` whose error bound also holds for the model with the
material. -/
def mesh : Mesh where
  n := L.n
  p := L.p
  a := L.m
  c := fun _ => 0
  f := fun k => [[L.f k]]
  uh := fun k => [[L.c0 k, L.qy k], [L.qx k]]
  sx := fun k => Poly2.add (L.rx k) [[L.lx k]]
  sy := fun k => Poly2.add (L.ry k) [[L.ly k]]
  g := L.g
  nbr := L.nbr
  kind := L.kind
  fx := fun k => [[L.lx k]]
  fy := fun k => [[L.ly k]]

/-- The checks on the material of triangle `k`: its curve rises, and `m` is right. -/
def lawOk (k : Nat) : Bool := (L.law k).rises 0 && (L.law k).strongAt (L.m k) (L.sq k)

/-- All the checks, on several cores. -/
def ok : Bool := L.mesh.okPar && Par.all L.lawOk (List.range L.n)

/-- The energy of the computed solution per area, less the work of the loads, as a polynomial on
triangle `k`: `W(|∇u_h|²) − F · ∇u_h − f u_h`. -/
def dens (k : Nat) : List (List Rat) :=
  Poly2.add [[(L.law k).energy (L.sq k) - (L.Fx k * L.qx k + L.Fy k * L.qy k)]]
    (Poly2.smul (-L.f k) [[L.c0 k, L.qy k], [L.qx k]])

/-- The part of triangle `k` in the total energy. -/
def share (k : Nat) : Rat := PolyTri.intTriZ (L.dens k) (L.p k 0) (L.p k 1) (L.p k 2)

/-- The total energy of the computed solution, each part rounded down to a short fraction. -/
def potDown : Rat := Par.sum (fun k => Mesh.downBits (L.share k)) (List.range L.n)

/-- The total energy of the computed solution, each part rounded up to a short fraction. -/
def potUp : Rat := Par.sum (fun k => Mesh.upBits (L.share k)) (List.range L.n)

end LawMesh

end HyperTri

end Englib
