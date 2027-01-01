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
  /-- Shear strength `c` of each triangle (with friction: the cohesion times `cos φ`). -/
  c : Nat → Rat
  /-- The sine of the friction angle `φ` of each triangle: 0 for a material without friction. -/
  s : Nat → Rat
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

/-- The stress of `s` on triangle `k` does not exceed the strength at corner `i`:
`√((σxx − σyy)² + 4 σxy²) ≤ 2 c − (σxx + σyy) sin φ` (Mohr–Coulomb; tension is positive), as a
comparison of squares. Since the stress is linear, it then holds everywhere. -/
def yieldOk (s : Stresses) (k i : Nat) : Bool :=
  let v := s k i
  let room := 2 * M.c k - (v.1 + v.2.1) * M.s k
  decide (0 ≤ room) &&
    decide ((v.1 - v.2.1) * (v.1 - v.2.1) + 4 * (v.2.2 * v.2.2) ≤ room * room)

/-- The friction of triangle `k` is a sine of an angle below a right angle, and its strength is
not negative. -/
def materialOk (k : Nat) : Bool := decide (0 ≤ M.c k) && decide (0 ≤ M.s k) && decide (M.s k < 1)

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
  decide (0 < M.J k) && M.materialOk k &&
    decide (xx.2.1 + xy.2.2 + lam * (M.body k).1 + (M.weight k).1 = 0) &&
    decide (xy.2.1 + yy.2.2 + lam * (M.body k).2 + (M.weight k).2 = 0) &&
    [0, 1, 2].all (fun i => M.yieldOk s k i && M.geoOk k i && M.stressSideOk s lam k i)

/-- **The stress field is admissible at load factor `lam`**: every check, on several cores. -/
def stressOk (s : Stresses) (lam : Rat) : Bool :=
  Par.all (M.stressTriOk s lam) (List.range M.base.n)

/-- How far the two sides of a cut open (`(other − own) · n`, times the length `|d|` of the side)
and how far they slip along each other (times `|d|`), when the material of the triangle moves with
`own` and what is beyond side `i` with `other`. -/
def jump (k i : Nat) (own other : Rat × Rat) : Rat × Rat :=
  let w := (other.1 - own.1, other.2 - own.2)
  (w.1 * (M.d k i).2 - w.2 * (M.d k i).1, dot w (M.d k i))

/-- A jump follows the flow rule of the material of triangle `m`: without friction it only slips;
with friction it opens at least `tan φ` times as far as it slips. -/
def flows (m : Nat) (j : Rat × Rat) : Bool :=
  if M.s m = 0 then decide (j.1 = 0)
  else decide (0 ≤ j.1) &&
    decide (M.s m * M.s m * (j.2 * j.2) ≤ (1 - M.s m * M.s m) * (j.1 * j.1))

/-- The absolute value. -/
def absQ (x : Rat) : Rat := max x (-x)

/-- The plastic work per time of a jump at one end of a side, in the material of triangle `m`:
`c` times the slip without friction, `c / sin φ` times the opening with friction. -/
def cost (m : Nat) (j : Rat × Rat) : Rat :=
  if M.s m = 0 then M.c m * absQ j.2 else M.c m / M.s m * j.1

/-- The jumps at the two ends of side `i` of triangle `k`: to the triangle on the other side, or
to the support, which does not move. -/
def jumps (v : Velocities) (k i : Nat) : (Rat × Rat) × (Rat × Rat) :=
  if M.base.kind k i = 0 then
    let k' := (M.base.nbr k i).1
    let i' := (M.base.nbr k i).2
    (M.jump k i (v k i) (v k' (nx i')), M.jump k i (v k (nx i)) (v k' i'))
  else (M.jump k i (v k i) (0, 0), M.jump k i (v k (nx i)) (0, 0))

/-- The jumps follow the flow rule of the material of triangle `m`, at both ends. -/
def flowsBoth (m : Nat) (j : (Rat × Rat) × (Rat × Rat)) : Bool := M.flows m j.1 && M.flows m j.2

/-- The plastic work per time along a side in the material of triangle `m`, times 2. -/
def costBoth (m : Nat) (j : (Rat × Rat) × (Rat × Rat)) : Rat := M.cost m j.1 + M.cost m j.2

/-- The checks of the velocity on side `i` of triangle `k`: between two triangles, the jump
follows the flow rule of one of the two materials; on a fixed side, that of the triangle; no
movement through a roller. -/
def velSideOk (v : Velocities) (k i : Nat) : Bool :=
  if M.base.kind k i = 0 then
    M.flowsBoth k (M.jumps v k i) || M.flowsBoth (M.base.nbr k i).1 (M.jumps v k i)
  else if M.base.kind k i = 2 then M.flowsBoth k (M.jumps v k i)
  else if M.base.kind k i = 3 then
    decide ((M.jumps v k i).1.1 = 0) && decide ((M.jumps v k i).2.1 = 0)
  else true

/-- The checks of the flow inside triangle `k`: without friction the volume does not change; with
friction it grows at least `sin φ` times the rate of shearing. -/
def flowOk (v : Velocities) (k : Nat) : Bool :=
  let x := M.fit k fun i => (v k i).1
  let y := M.fit k fun i => (v k i).2
  let grows := x.2.1 + y.2.2
  if M.s k = 0 then decide (grows = 0)
  else decide (0 ≤ grows) && decide (M.s k * M.s k *
    ((x.2.1 - y.2.2) * (x.2.1 - y.2.2) + (x.2.2 + y.2.1) * (x.2.2 + y.2.1)) ≤ grows * grows)

/-- The checks of the velocity on triangle `k`: its flow and its sides. -/
def velTriOk (v : Velocities) (k : Nat) : Bool :=
  decide (0 < M.J k) && M.materialOk k && M.flowOk v k &&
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

/-- The plastic work per time inside triangle `k`: without friction
`c √((∂x vx − ∂y vy)² + (∂y vx + ∂x vy)²)` times the area, with friction `c / sin φ` times the
growth of the volume. -/
def inner (v : Velocities) (k : Nat) : Rat :=
  let x := M.fit k fun i => (v k i).1
  let y := M.fit k fun i => (v k i).2
  (if M.s k = 0 then
    M.c k * sqrtUpQ ((x.2.1 - y.2.2) * (x.2.1 - y.2.2) + (x.2.2 + y.2.1) * (x.2.2 + y.2.1))
  else M.c k / M.s k * (x.2.1 + y.2.2)) * M.intLin k (1, 0, 0)

/-- The plastic work per time along side `i` of triangle `k`: on a shared side half of it (the
other half is counted from the other triangle), in the material whose flow rule the jump follows,
the cheaper one if it follows both; on a fixed side, against the support. -/
def slip (v : Velocities) (k i : Nat) : Rat :=
  if M.base.kind k i = 0 then
    let k' := (M.base.nbr k i).1
    let j := M.jumps v k i
    (if M.flowsBoth k j then
      if M.flowsBoth k' j then min (M.costBoth k j) (M.costBoth k' j) else M.costBoth k j
    else M.costBoth k' j) / 4
  else if M.base.kind k i = 2 then M.costBoth k (M.jumps v k i) / 2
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
