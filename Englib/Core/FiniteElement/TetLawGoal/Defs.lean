/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetLaw.Defs
public import Englib.Core.FiniteElement.TetGoal.Defs

/-!
# A quantity of interest when the conductivity depends on the temperature: definitions

The definitions of `Englib.Core.FiniteElement.TetLawGoal` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ValueLaw

variable (A : ValueLaw)

/-- Every slope of the curve, and the slope 0 outside its points, is within `J` of `be`. -/
def bends (be J : Rat) : Bool :=
  decide (be - J ≤ 0) && decide (0 ≤ be + J) &&
    isChainB (fun p q => decide (be - J ≤ Table.sl p q) && decide (Table.sl p q ≤ be + J)) A.pts

end ValueLaw

namespace HyperTet

/-- A quantity of interest `Σ ∫ w0 u` plus `ws` times the average of `u` on each face that is not
fixed, and a second finite element solution `z_h` that tells how errors of `u_h` change it. -/
structure LawGoal where
  /-- The weight on `u`, per tetrahedron. -/
  w0 : Nat → Rat
  /-- The weight on the average of `u` over each face. -/
  ws : Nat → Nat → Rat
  /-- The value of `z_h` at the origin, per tetrahedron. -/
  z0 : Nat → Rat
  /-- The slope of `z_h`, per tetrahedron. -/
  Gz : Nat → Fin 3 → Rat
  /-- The balanced flux of the second problem. -/
  s : Nat → Fin 3 → Poly
  /-- The slope of the line `al + be u` times the product of the slopes of `u_h` and `z_h`, or a
  number close to it. -/
  r : Nat → Rat
  /-- How the products of two errors are shared out. -/
  theta : Rat
  /-- The same for the bends of the curves. -/
  theta2 : Rat
  /-- At least `1/2`, and at least `nu / m` on every tetrahedron. -/
  ratio : Rat
  /-- How much the slope of the curve can differ from that of the line `al + be u`. -/
  J : Nat → Rat
  /-- How far beyond the values of `u_h` the line still fits. -/
  d : Nat → Rat
  /-- What bends of the curve outside the values of `u_h` add, per volume. -/
  ex1 : Nat → Rat
  /-- What bends of the curve inside the values of `u_h` add, per volume. -/
  ex2 : Nat → Rat

/-- The square of the size of the slope of `z_h`. -/
def LawGoal.Gz2 (D : LawGoal) (k : Nat) : Rat :=
  D.Gz k 0 * D.Gz k 0 + D.Gz k 1 * D.Gz k 1 + D.Gz k 2 * D.Gz k 2

namespace LawMesh

variable (L : LawMesh) (D : LawGoal)

/-- The product of the slopes of `u_h` and `z_h`. -/
def GG (k : Nat) : Rat := L.G k 0 * D.Gz k 0 + L.G k 1 * D.Gz k 1 + L.G k 2 * D.Gz k 2

/-- The size of that product. -/
def absGG (k : Nat) : Rat := max (L.GG D k) (-L.GG D k)

/-- How far `r` is from the number it stands for. -/
def off (k : Nat) : Rat :=
  let x := L.be k * L.GG D k - D.r k
  max x (-x)

/-- The second problem. Its load is the quantity of interest, less what the change of the
conductivity with the temperature does to the first flux. -/
def dual : Mesh :=
  { L.base with
    a := L.m
    f := fun k => lin (D.w0 k - D.r k) 0 0 0
    uh := fun k => lin (D.z0 k) (D.Gz k 0) (D.Gz k 1) (D.Gz k 2)
    s := D.s
    g := fun _ _ => []
    inflow := D.ws
    l := fun k j => Poly3.smul (D.Gz k j)
      (Poly3.add (lin (L.m k - L.al k) 0 0 0) (Poly3.smul (-L.be k) (L.uh k))) }

/-- The quantity of interest as a load, with `z_h`: what the estimate needs. -/
def weight : Mesh :=
  { L.dual D with
    f := fun k => lin (D.w0 k) 0 0 0
    l := fun _ _ => [] }

/-- The checks for the quantity of interest on tetrahedron `k`. -/
def goalCellOk (k : Nat) : Bool :=
  let t := (List.range 4).map fun i => L.at_ k (L.base.p k i)
  let lo := t.foldl min (L.at_ k (L.base.p k 0))
  let hi := t.foldl max (L.at_ k (L.base.p k 0))
  let q := L.absGG D k * D.J k
  let o := L.off D k
  let c := 4 * D.theta2 * L.cov k
  (L.law k).bends (L.be k) (D.J k) &&
    (L.law k).near (lo - D.d k) (hi + D.d k) (L.al k) (L.be k) (L.dev k) &&
    decide (0 ≤ D.d k) && decide (0 ≤ D.ex1 k) && decide (0 ≤ D.ex2 k) && decide (0 ≤ L.dev k) &&
    decide (0 < L.m k) && decide (L.nu k ≤ D.ratio * L.m k) &&
    decide (L.lip k * L.lip k * D.Gz2 k ≤ 4 * (D.theta * D.theta) * L.cov k * L.m k) &&
    decide (L.dev k * L.dev k * D.Gz2 k ≤ 4 * D.theta * L.m k * D.ex2 k) &&
    decide (o * o ≤ c * D.ex1 k) && decide ((q + o) * (q + o) ≤ c * (D.ex1 k + q * D.d k))

/-- All the checks for the quantity of interest. -/
def goalOk : Bool :=
  (L.dual D).okPar && decide (0 ≤ D.theta) && decide (0 ≤ D.theta2) && decide (1 ≤ 2 * D.ratio) &&
    Par.all (L.goalCellOk D) (List.range L.base.n)

/-- The bound of the second problem, rounded up. The faces that exchange count twice. -/
def goalEta : Rat :=
  let M := L.dual D
  M.eta2Par + Par.sum (fun k => HyperTri.Mesh.upBits
    (M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 + M.faceShare k 3)) (List.range L.base.n)

/-- What the bends of the curves add to the width of the range, rounded up. -/
def goalExtra : Rat :=
  Par.sum (fun k => HyperTri.Mesh.upBits
    (L.vol k * (L.dev k * L.absGG D k + D.ex1 k + D.ex2 k))) (List.range L.base.n)

/-- Half of the width of the range, from the bounds `t` and `tz` of the two problems. -/
def goalHalf (t tz : Rat) : Rat :=
  tz * t + (2 * D.theta + (D.theta + D.theta2) * D.ratio) * t ^ 2 + L.goalExtra D

end LawMesh

end HyperTet

end Englib
