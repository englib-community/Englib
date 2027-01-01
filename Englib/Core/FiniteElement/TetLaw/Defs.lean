/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tet.Defs
public import Englib.Core.Table.Defs

/-!
# Conductivity that depends on the temperature: definitions

The definitions of `Englib.Core.FiniteElement.TetLaw` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- A coefficient given as a function of the solution `u` (a conductivity as a function of the
temperature): points `(u, k)` with growing `u`, straight lines in between, constant before the first
point and after the last one. -/
structure ValueLaw where
  /-- The first point. -/
  first : Rat × Rat
  /-- The other points. -/
  rest : List (Rat × Rat)

namespace ValueLaw

variable (A : ValueLaw)

/-- The points, with one more before the first that makes the curve constant there. -/
def pts : List (Rat × Rat) := (A.first.1 - 1, A.first.2) :: A.first :: A.rest

/-- The coefficient at `u`. -/
def val (u : Rat) : Rat := Table.interpQ A.pts u

/-- The points have growing `u`, and every coefficient is at least `low`. -/
def ok (low : Rat) : Bool :=
  isChainB (fun p q => decide (p.1 < q.1)) A.pts && A.pts.all fun p => decide (low ≤ p.2)

/-- Every slope lies between `-lip` and `lip`. -/
def gentle (lip : Rat) : Bool :=
  isChainB (fun p q => decide (-lip ≤ Table.sl p q) && decide (Table.sl p q ≤ lip)) A.pts

/-- On `[lo, hi]` the curve stays within `dev` of the line `al + be u`: checked at the two ends and
at the points in between. -/
def near (lo hi al be dev : Rat) : Bool :=
  let fits := fun (t v : Rat) =>
    decide (v - (al + be * t) ≤ dev) && decide (-dev ≤ v - (al + be * t))
  fits lo (A.val lo) && fits hi (A.val hi) &&
    A.pts.all fun p => decide (p.1 ≤ lo) || decide (hi ≤ p.1) || fits p.1 p.2

end ValueLaw

namespace HyperTet

/-- A finite element result with coefficients that depend on the solution, on a mesh of tetrahedra,
with what the proof needs. -/
structure LawMesh where
  /-- The mesh, its faces, `c`, the load `f` and the balanced flux `s`. The fields `a`, `uh` and `l`
  are not used: `LawMesh.mesh` replaces them. -/
  base : Mesh
  /-- The coefficient `k(u)` of each tetrahedron. -/
  law : Nat → ValueLaw
  /-- The value of `u_h` at the origin, per tetrahedron. -/
  c0 : Nat → Rat
  /-- The slope of `u_h`, per tetrahedron. -/
  G : Nat → Fin 3 → Rat
  /-- The smallest coefficient of the material. -/
  low : Nat → Rat
  /-- The largest slope of the coefficient. -/
  lip : Nat → Rat
  /-- The line `al + be u` that stands for the coefficient near `u_h`: its value at `u = 0`. -/
  al : Nat → Rat
  /-- The slope of that line. -/
  be : Nat → Rat
  /-- How far the coefficient is from that line, for the values of `u_h` in the tetrahedron. -/
  dev : Nat → Rat
  /-- The part of the coefficient in which the error is measured. -/
  m : Nat → Rat
  /-- The part that pays for the change of the coefficient. -/
  mu : Nat → Rat
  /-- The part that pays for the size of the error itself (with the field `w`). -/
  nu : Nat → Rat
  /-- The part that pays for `dev`. -/
  rho : Nat → Rat
  /-- The weight of the square of the error that `w` covers. -/
  cov : Nat → Rat
  /-- What `dev` adds to the bound, per volume. -/
  extra : Nat → Rat
  /-- The second balanced field is `w = wa + wd (x, y, z)`: its value at the origin. -/
  wa : Nat → Fin 3 → Rat
  /-- A third of the divergence of `w`. -/
  wd : Nat → Rat
  /-- What `w` carries out through each face that exchanges. -/
  wf : Nat → Nat → Rat

namespace LawMesh

variable (L : LawMesh)

/-- The linear polynomial `a + b x + c y + d z`. -/
def lin (a b c d : Rat) : Poly := [[[a, d], [c]], [[b]]]

/-- The computed solution on tetrahedron `k`. -/
def uh (k : Nat) : Poly := lin (L.c0 k) (L.G k 0) (L.G k 1) (L.G k 2)

/-- The linear problem that the solution is compared with: the coefficient `m`, and a load on the
slope that makes the two fluxes equal at `u_h`. -/
def mesh : Mesh :=
  { L.base with
    a := L.m
    uh := L.uh
    l := fun k j => Poly3.smul (L.G k j)
      (Poly3.add (lin (L.m k - L.al k) 0 0 0) (Poly3.smul (-L.be k) (L.uh k))) }

/-- The mesh with the second field `w`. -/
def wmesh : Mesh :=
  { L.base with
    a := fun _ => 1
    c := fun _ => 0
    f := fun k => lin (-(3 * L.wd k)) 0 0 0
    uh := fun _ => []
    s := fun k j => lin (L.wa k j) (if j = 0 then L.wd k else 0) (if j = 1 then L.wd k else 0)
      (if j = 2 then L.wd k else 0)
    g := fun _ _ => []
    inflow := fun _ _ => 0
    l := fun _ _ => [] }

/-- The value of `u_h` at a point of tetrahedron `k`. -/
def at_ (k : Nat) (P : Pt) : Rat := L.c0 k + L.G k 0 * P.1 + L.G k 1 * P.2.1 + L.G k 2 * P.2.2

/-- The square of the size of the slope of `u_h`. -/
def G2 (k : Nat) : Rat := L.G k 0 * L.G k 0 + L.G k 1 * L.G k 1 + L.G k 2 * L.G k 2

/-- At the corner `P`, the divergence of `w` covers `|w|² / nu` and `cov`. -/
def covers (k : Nat) (P : Pt) : Bool :=
  let x := L.wa k 0 + L.wd k * P.1
  let y := L.wa k 1 + L.wd k * P.2.1
  let z := L.wa k 2 + L.wd k * P.2.2
  decide (x * x + y * y + z * z + L.nu k * L.cov k ≤ L.nu k * (3 * L.wd k))

/-- The checks of face `i` of tetrahedron `k` for the field `w`, if it exchanges: `w` carries `wf`
out, at most a quarter of the exchange coefficient. -/
def rimOk (k i : Nat) : Bool :=
  !(L.base.kind k i == 3) ||
    (Poly2.isZero (Poly2.add (Mesh.flux (L.base.fP k i) (L.base.fQ k i) (L.base.fR k i)
      (L.wmesh.r k)) [[-(2 * L.wf k i)]]) && decide (4 * L.wf k i ≤ L.base.h k i))

/-- The checks of the material and of the field `w` on tetrahedron `k`. -/
def lawOk (k : Nat) : Bool :=
  let t := (List.range 4).map fun i => L.at_ k (L.base.p k i)
  let lo := t.foldl min (L.at_ k (L.base.p k 0))
  let hi := t.foldl max (L.at_ k (L.base.p k 0))
  let b := L.lip k * L.lip k * L.G2 k
  (L.law k).ok (L.low k) && (L.law k).gentle (L.lip k) &&
    (L.law k).near lo hi (L.al k) (L.be k) (L.dev k) &&
    decide (0 ≤ L.lip k) && decide (0 < L.mu k) && decide (0 < L.nu k) && decide (0 ≤ L.rho k) &&
    decide (0 ≤ L.cov k) && decide (0 ≤ L.extra k) && decide (0 ≤ L.dev k) &&
    decide (L.m k + L.mu k + L.nu k + L.rho k ≤ L.low k) &&
    decide (b ≤ 4 * L.mu k * L.cov k) &&
    decide (L.dev k * L.dev k * L.G2 k ≤ 4 * L.rho k * L.extra k) &&
    (List.range 4).all (fun i => L.covers k (L.base.p k i)) &&
    (List.range 4).all (L.rimOk k)

/-- All the checks. -/
def ok : Bool :=
  L.mesh.okPar && L.wmesh.okPar && Par.all L.lawOk (List.range L.base.n)

/-- The volume of tetrahedron `k`. -/
def vol (k : Nat) : Rat := L.mesh.mulOn k [[[1]]] [[[1]]]

/-- What the lines in place of the coefficients add to the bound, rounded up. -/
def extraUp : Rat :=
  Par.sum (fun k => HyperTri.Mesh.upBits (2 * (L.vol k * L.extra k))) (List.range L.base.n)

/-- **The bound**, rounded up. -/
def bound : Rat := L.mesh.eta2Par + L.extraUp

end LawMesh

end HyperTet

end Englib
