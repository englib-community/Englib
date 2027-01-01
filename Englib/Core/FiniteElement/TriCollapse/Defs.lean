/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Clearance.Cone.Defs
public import Englib.Core.Poly.Tri.Defs
public import Englib.Core.FiniteElement.Tri.Defs

/-!
# Collapse loads of plane bodies on triangle meshes: definitions

The definitions of `Englib.Core.FiniteElement.TriCollapse` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace TriCollapse

open HyperTri (nx)
open PolyTri (intTri)
open HyperTri.Mesh (Jq upBits)

/-- A plane body made of triangles, with its strength and its loads. The geometry is `base`: only
its triangles, corners, neighbours and kinds of side are used. A side is of kind `0` (shared),
`1` (loaded, possibly by nothing), `2` (fixed) or `3` (roller: no movement across it). Loads on
sides are total forces on the side, per unit of thickness. -/
structure Mesh where
  /-- The triangles and their sides. -/
  base : HyperTri.Mesh
  /-- Shear strength `c` of each triangle. -/
  c : Nat → Rat
  /-- The force on side `i` of triangle `k` that the load factor multiplies. -/
  live : Nat → Nat → Rat × Rat
  /-- The force on side `i` of triangle `k` that is always there. -/
  dead : Nat → Nat → Rat × Rat
  /-- The force per area in triangle `k` that the load factor multiplies. -/
  body : Nat → Rat × Rat
  /-- The force per area in triangle `k` that is always there. -/
  weight : Nat → Rat × Rat

/-- The stress `(σxx, σyy, σxy)` at corner `i` of triangle `k`; linear on each triangle. -/
abbrev Stresses := Nat → Nat → Rat × Rat × Rat

/-- The velocity at corner `i` of triangle `k`; linear on each triangle, and free to jump along a
side from one triangle to the next. -/
abbrev Velocities := Nat → Nat → Rat × Rat

namespace Mesh

variable (M : Mesh)

/-- Corner `i` of triangle `k`. -/
def p (k i : Nat) : Rat × Rat := M.base.p k i

/-- Twice the area of triangle `k`. -/
def J (k : Nat) : Rat := Jq (M.p k 0) (M.p k 1) (M.p k 2)

/-- The linear function `α + β x + γ y` with value `f i` at corner `i` of triangle `k`:
`(α, β, γ)`. -/
def fit (k : Nat) (f : Nat → Rat) : Rat × Rat × Rat :=
  let P0 := M.p k 0
  let P1 := M.p k 1
  let P2 := M.p k 2
  let gx := (f 0 * (P1.2 - P2.2) + f 1 * (P2.2 - P0.2) + f 2 * (P0.2 - P1.2)) / M.J k
  let gy := (f 0 * (P2.1 - P1.1) + f 1 * (P0.1 - P2.1) + f 2 * (P1.1 - P0.1)) / M.J k
  (f 0 - gx * P0.1 - gy * P0.2, gx, gy)

/-- The side from corner `i` of triangle `k` to the next one, as a vector. -/
def d (k i : Nat) : Rat × Rat :=
  ((M.p k (nx i)).1 - (M.p k i).1, (M.p k (nx i)).2 - (M.p k i).2)

/-- The force that a stress `s` puts through side `i` of triangle `k`, if it were constant: the
stress times the outward normal, whose length is the length of the side. -/
def force (k i : Nat) (s : Rat × Rat × Rat) : Rat × Rat :=
  (s.1 * (M.d k i).2 - s.2.2 * (M.d k i).1, s.2.2 * (M.d k i).2 - s.2.1 * (M.d k i).1)

/-- The side's force at load factor `lam`. -/
def load (lam : Rat) (k i : Nat) : Rat × Rat :=
  (lam * (M.live k i).1 + (M.dead k i).1, lam * (M.live k i).2 + (M.dead k i).2)

/-- The dot product. -/
def dot (a b : Rat × Rat) : Rat := a.1 * b.1 + a.2 * b.2

/-- The checks of the geometry of side `i` of triangle `k`: its kind, and for a shared side, that
the two triangles have the same side in opposite directions. -/
def geoOk (k i : Nat) : Bool :=
  if M.base.kind k i = 0 then
    let k' := (M.base.nbr k i).1
    let i' := (M.base.nbr k i).2
    decide (k' < M.base.n) && decide (i' < 3) && decide (M.base.nbr k' i' = (k, i)) &&
      decide (M.base.kind k' i' = 0) && decide (M.p k' i' = M.p k (nx i)) &&
      decide (M.p k' (nx i') = M.p k i)
  else decide (M.base.kind k i ≤ 3)

/-- The stress of `s` on triangle `k` does not exceed the shear strength at corner `i`:
`(σxx − σyy)² + 4 σxy² ≤ 4 c²`. Since the stress is linear, it then holds everywhere. -/
def yieldOk (s : Stresses) (k i : Nat) : Bool :=
  let v := s k i
  decide ((v.1 - v.2.1) * (v.1 - v.2.1) + 4 * (v.2.2 * v.2.2) ≤ 4 * (M.c k * M.c k))

/-- The checks of the stress on side `i` of triangle `k`, at load factor `lam`. -/
def stressSideOk (s : Stresses) (lam : Rat) (k i : Nat) : Bool :=
  if M.base.kind k i = 0 then
    let k' := (M.base.nbr k i).1
    let i' := (M.base.nbr k i).2
    decide (M.force k i (s k i) = M.force k i (s k' (nx i'))) &&
      decide (M.force k i (s k (nx i)) = M.force k i (s k' i'))
  else if M.base.kind k i = 1 then
    decide (M.force k i (s k i) = M.load lam k i) &&
      decide (M.force k i (s k (nx i)) = M.load lam k i)
  else if M.base.kind k i = 3 then
    decide (dot (M.force k i (s k i)) (M.d k i) = dot (M.load lam k i) (M.d k i)) &&
      decide (dot (M.force k i (s k (nx i))) (M.d k i) = dot (M.load lam k i) (M.d k i))
  else true

/-- The checks of the stress on triangle `k`: balance, strength and sides. -/
def stressTriOk (s : Stresses) (lam : Rat) (k : Nat) : Bool :=
  let xx := M.fit k fun i => (s k i).1
  let yy := M.fit k fun i => (s k i).2.1
  let xy := M.fit k fun i => (s k i).2.2
  decide (0 < M.J k) && decide (0 ≤ M.c k) &&
    decide (xx.2.1 + xy.2.2 + lam * (M.body k).1 + (M.weight k).1 = 0) &&
    decide (xy.2.1 + yy.2.2 + lam * (M.body k).2 + (M.weight k).2 = 0) &&
    [0, 1, 2].all (fun i => M.yieldOk s k i && M.geoOk k i && M.stressSideOk s lam k i)

/-- **The stress field is admissible at load factor `lam`**: every check, on several cores. -/
def stressOk (s : Stresses) (lam : Rat) : Bool :=
  Par.all (M.stressTriOk s lam) (List.range M.base.n)

/-- How much the velocity `v` of triangle `k` moves across side `i`, times the length of the
side, at corner `j`. -/
def across (v : Nat × Nat → Rat × Rat) (k i : Nat) (j : Nat × Nat) : Rat :=
  (v j).1 * (M.d k i).2 - (v j).2 * (M.d k i).1

/-- The checks of the velocity on side `i` of triangle `k`: no opening or overlap of the two
sides of a shared side, and no movement across a fixed side or a roller. -/
def velSideOk (v : Velocities) (k i : Nat) : Bool :=
  let w := fun (j : Nat × Nat) => v j.1 j.2
  if M.base.kind k i = 0 then
    let k' := (M.base.nbr k i).1
    let i' := (M.base.nbr k i).2
    decide (M.across w k i (k, i) = M.across w k i (k', nx i')) &&
      decide (M.across w k i (k, nx i) = M.across w k i (k', i'))
  else if M.base.kind k i = 2 ∨ M.base.kind k i = 3 then
    decide (M.across w k i (k, i) = 0) && decide (M.across w k i (k, nx i) = 0)
  else true

/-- The checks of the velocity on triangle `k`: no change of volume, and its sides. -/
def velTriOk (v : Velocities) (k : Nat) : Bool :=
  let x := M.fit k fun i => (v k i).1
  let y := M.fit k fun i => (v k i).2
  decide (0 < M.J k) && decide (0 ≤ M.c k) && decide (x.2.1 + y.2.2 = 0) &&
    [0, 1, 2].all (fun i => M.geoOk k i && M.velSideOk v k i)

/-- **The velocity field is a mechanism**: every check, on several cores. -/
def velOk (v : Velocities) : Bool := Par.all (M.velTriOk v) (List.range M.base.n)

/-- A fraction at least the square root of `q`. Checked: if the candidate fails, a safe number is
used instead. -/
def sqrtUpQ (q : Rat) : Rat :=
  let e : Nat := (132 + q.den.log2 - q.num.natAbs.log2) / 2
  let s : Rat := 2 ^ e
  let r : Rat := (Englib.Core.Clearance.isqrtUp (q * (s * s)).ceil.toNat : Rat) / s
  if 0 ≤ r ∧ q ≤ r * r then r else max 1 q

/-- The integral of the linear function `α + β x + γ y` over triangle `k`. -/
def intLin (k : Nat) (a : Rat × Rat × Rat) : Rat :=
  intTri [[a.1, a.2.2], [a.2.1]] (M.p k 0) (M.p k 1) (M.p k 2)

/-- The plastic work per time inside triangle `k`: `c √((∂x vx − ∂y vy)² + (∂y vx + ∂x vy)²)`
times the area. -/
def inner (v : Velocities) (k : Nat) : Rat :=
  let x := M.fit k fun i => (v k i).1
  let y := M.fit k fun i => (v k i).2
  M.c k * sqrtUpQ ((x.2.1 - y.2.2) * (x.2.1 - y.2.2) + (x.2.2 + y.2.1) * (x.2.2 + y.2.1)) *
    M.intLin k (1, 0, 0)

/-- The absolute value. -/
def absQ (x : Rat) : Rat := max x (-x)

/-- The plastic work per time of slip along side `i` of triangle `k`: on a shared side half of it
(the other half is counted from the other triangle), with the smaller strength; on a fixed side,
against the support. -/
def slip (v : Velocities) (k i : Nat) : Rat :=
  if M.base.kind k i = 0 then
    let k' := (M.base.nbr k i).1
    let i' := (M.base.nbr k i).2
    min (M.c k) (M.c k') *
      (absQ (dot (v k i) (M.d k i) - dot (v k' (nx i')) (M.d k i)) +
        absQ (dot (v k (nx i)) (M.d k i) - dot (v k' i') (M.d k i))) / 4
  else if M.base.kind k i = 2 then
    M.c k * (absQ (dot (v k i) (M.d k i)) + absQ (dot (v k (nx i)) (M.d k i))) / 2
  else 0

/-- The share of triangle `k` in the plastic work of the mechanism, rounded up. -/
def lossTri (v : Velocities) (k : Nat) : Rat :=
  upBits (M.inner v k + (M.slip v k 0 + M.slip v k 1 + M.slip v k 2))

/-- **The plastic work per time** of the mechanism (an upper bound of it, rounded up). -/
def loss (v : Velocities) : Rat := Par.sum (M.lossTri v) (List.range M.base.n)

/-- The work per time of the forces on side `i` of triangle `k`, if it is loaded or a roller. -/
def sideWork (f : Nat → Nat → Rat × Rat) (v : Velocities) (k i : Nat) : Rat :=
  if M.base.kind k i = 1 ∨ M.base.kind k i = 3 then
    (dot (f k i) (v k i) + dot (f k i) (v k (nx i))) / 2
  else 0

/-- The work per time of the loads `f` on the sides and `b` in the triangles, in triangle `k`. -/
def workTri (f : Nat → Nat → Rat × Rat) (b : Nat → Rat × Rat) (v : Velocities) (k : Nat) : Rat :=
  M.sideWork f v k 0 + M.sideWork f v k 1 + M.sideWork f v k 2 +
    M.intLin k (M.fit k fun i => dot (b k) (v k i))

/-- The work per time of a set of loads. -/
def work (f : Nat → Nat → Rat × Rat) (b : Nat → Rat × Rat) (v : Velocities) : Rat :=
  Par.sum (M.workTri f b v) (List.range M.base.n)

/-- **The mechanism shows that the body cannot carry more than `hi` times the live loads**: the
live loads do work on it, and its plastic work, less the work of the dead loads, is at most `hi`
times that work. -/
def upperOk (v : Velocities) (hi : Rat) : Bool :=
  M.velOk v && decide (0 < M.work M.live M.body v) &&
    decide (M.loss v - M.work M.dead M.weight v ≤ hi * M.work M.live M.body v)

end Mesh

end TriCollapse

end Englib
