/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Clearance.Defs

/-!
# A piece of a circular arc, as a quad: definitions

What the checker runs; the theorems are in `Englib.Core.Clearance.Cone`. The pieces: the points
`c + t`, where `t = α u + β v` with `α, β ≥ 0` (a cone between the directions `u` and `v`) and
`rlo ≤ |t| ≤ rhi` (an annulus around `c`). A circular arc, at most a spiral between two radii, is
covered by such pieces. No square root and no angle: the length of a vector is bounded by whole
numbers whose squares are checked.
-/

@[expose] public section

namespace Englib.Core.Clearance

/-- A whole number whose square is at least `n`: the smallest, found by bisection. The checker does
not rely on it: it checks the square. -/
def isqrtUp (n : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := n + 1
  for _ in [0:140] do
    if hi ≤ lo + 1 then break
    let mid := (lo + hi) / 2
    if n ≤ mid * mid then hi := mid else lo := mid
  return hi

/-- The largest whole number whose square is at most `n`. -/
def isqrtDown (n : Nat) : Nat :=
  let r := isqrtUp n
  if r * r ≤ n then r else r - 1

/-- The half-plane of a direction: 0 for an angle in `[0, π)`, 1 for `[π, 2π)`. -/
def Pt.half (p : Pt) : Nat := if 0 < p.y || (p.y == 0 && 0 < p.x) then 0 else 1

/-- The angle of `p` is less than the angle of `q`, both counted from 0 counter-clockwise
(`[0, 2π)`), without trigonometry. -/
def Pt.angleLt (p q : Pt) : Bool :=
  p.half < q.half || (p.half == q.half && 0 < p.x * q.y - p.y * q.x)

/-- The directions that cover the sweep counter-clockwise from `s` to `e`, as the cones of pairs of
consecutive directions, each at most a quarter turn: `s`, the axes strictly between, `e`. When `e`
points the same way as `s` the sweep is a whole turn. The axes have the size of the larger of the
two. -/
def sectorChain (s e : Pt) : List (Pt × Pt) :=
  let a : Int := max (s.x.natAbs + s.y.natAbs) (e.x.natAbs + e.y.natAbs)
  let axes : List Pt := [⟨a, 0⟩, ⟨0, a⟩, ⟨-a, 0⟩, ⟨0, -a⟩]
  let same := s.x * e.y - s.y * e.x == 0 && 0 < s.x * e.x + s.y * e.y
  let between : List Pt :=
    if same then axes.filter (s.angleLt ·) ++ axes.filter (·.angleLt s)
    else if s.angleLt e then axes.filter fun x => s.angleLt x && x.angleLt e
    else axes.filter (s.angleLt ·) ++ axes.filter (·.angleLt e)
  let dirs := (s :: between) ++ [e]
  dirs.zip dirs.tail

/-- The quad that holds the points `c + α u + β v` of the cone between `u` and `v` whose distance
from `c` is between `rlo` and `rhi`. With `m = u + v`, `um = u·m` and `vm = v·m`: the trapezoid of
the points `α u + β v` whose `α um + β vm` lies between `L` and `H`, where `H = rhi·hm` for a bound
`hm ≥ |m|`, and `L` is a lower bound of `rlo` times the smaller of `um/|u|` and `vm/|v|`. Its
corners, times the common denominator `d = um·vm`, are whole numbers. -/
def coneQuadOf (c u v : Pt) (L H : Int) : Quad :=
  let um := u.x * (u.x + v.x) + u.y * (u.y + v.y)
  let vm := v.x * (u.x + v.x) + v.y * (u.y + v.y)
  let d := um * vm
  { d := d
    x0 := d * c.x + u.x * L * vm, y0 := d * c.y + u.y * L * vm
    x1 := d * c.x + u.x * H * vm, y1 := d * c.y + u.y * H * vm
    x2 := d * c.x + v.x * H * um, y2 := d * c.y + v.y * H * um
    x3 := d * c.x + v.x * L * um, y3 := d * c.y + v.y * L * um }

/-- The quad of a piece, or `none` if the numbers do not allow it: both directions must make an
acute angle with their sum, and the bounds on the lengths must hold. -/
def coneQuad (c : Pt) (rlo rhi : Int) (u v : Pt) : Option Quad :=
  let um := u.x * (u.x + v.x) + u.y * (u.y + v.y)
  let vm := v.x * (u.x + v.x) + v.y * (u.y + v.y)
  let hu := (isqrtUp (u.x * u.x + u.y * u.y).toNat : Int)
  let hv := (isqrtUp (v.x * v.x + v.y * v.y).toNat : Int)
  let hm := (isqrtUp ((u.x + v.x) * (u.x + v.x) + (u.y + v.y) * (u.y + v.y)).toNat : Int)
  if 0 < um && 0 < vm && 0 < hu && 0 < hv && 0 ≤ hm &&
      u.x * u.x + u.y * u.y ≤ hu * hu && v.x * v.x + v.y * v.y ≤ hv * hv &&
      (u.x + v.x) * (u.x + v.x) + (u.y + v.y) * (u.y + v.y) ≤ hm * hm &&
      0 ≤ rlo && rlo ≤ rhi then
    some (coneQuadOf c u v (min (rlo * um / hu) (rlo * vm / hv)) (rhi * hm))
  else none

/-- The piece between `u` and `v` passes `ok`, or both halves (the cones between `u` and `u + v`,
and between `u + v` and `v`) do, cut again up to `n` times. -/
def coneAll (ok : Quad → Bool) (c : Pt) (rlo rhi : Int) : Nat → Pt → Pt → Bool
  | 0, u, v => (coneQuad c rlo rhi u v).any ok
  | n + 1, u, v => (coneQuad c rlo rhi u v).any ok ||
    (coneAll ok c rlo rhi n u ⟨u.x + v.x, u.y + v.y⟩ &&
      coneAll ok c rlo rhi n ⟨u.x + v.x, u.y + v.y⟩ v)

end Englib.Core.Clearance
