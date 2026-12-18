/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.ToolRoom.Defs

/-!
# Room to swing a spanner: definitions

The definitions of `Englib.Practice.SpannerSwing` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.SpannerSwing

open ToolRoom (Obstacle)

/-- A plane vector (or point), in the view from above. -/
abbrev Vec := Rat × Rat

/-- Dot product. -/
def dot (a b : Vec) : Rat := a.1 * b.1 + a.2 * b.2

/-- Cross product (positive when `b` is counterclockwise from `a`). -/
def cross (a b : Vec) : Rat := a.1 * b.2 - a.2 * b.1

/-- Squared length. -/
def len2 (a : Vec) : Rat := dot a a

/-- A bolt and the swing of its spanner. -/
structure Swing where
  /-- Position of the bolt. -/
  x : Rat
  /-- Position of the bolt. -/
  y : Rat
  /-- Direction of the spanner at the start of the swing (any length). -/
  a : Vec
  /-- Direction of the spanner at the end of the swing (any length), counterclockwise from
  `a` by at most half a turn. -/
  e : Vec
  /-- Length of the spanner, from the bolt's centre to the far end. -/
  L : Rat
  /-- Half the width of the spanner's widest part. -/
  w : Rat
  deriving Repr, Inhabited

/-- The points (seen from the bolt) that the spanner's centre line passes over: between the
start and end directions, and within the spanner's length. -/
def Swept (s : Swing) (p : Vec) : Prop :=
  (∃ t u : Rat, 0 ≤ t ∧ 0 ≤ u ∧ p = (t * s.a.1 + u * s.e.1, t * s.a.2 + u * s.e.2)) ∧
    len2 p ≤ s.L ^ 2

/-- The centre of an obstacle, seen from the bolt. -/
def rel (s : Swing) (o : Obstacle) : Vec := (o.x - s.x, o.y - s.y)

/-- **Every spanner can swing**: every point its centre line passes over is at least the
obstacle's radius plus the spanner's half-width from the obstacle's centre (compared on
squares). It says nothing about the spanner's grip on the nut or the force needed. -/
def Clear {n : Nat} (sw : Fin n → Swing) (obs : Array Obstacle) : Prop :=
  ∀ i, ∀ o ∈ obs.toList, ∀ p, Swept (sw i) p →
    (o.r + (sw i).w) ^ 2 ≤ len2 (p.1 - (rel (sw i) o).1, p.2 - (rel (sw i) o).2)

/-- A wall: the points `p` with `g · p ≤ h`. -/
abbrev Wall := Vec × Rat

/-- The wall along the start direction (the slice is on its counterclockwise side). -/
def side1 (s : Swing) : Vec := (s.a.2, -s.a.1)

/-- The wall along the end direction. -/
def side2 (s : Swing) : Vec := (-s.e.2, s.e.1)

/-- A wall that the slice cannot cross: `h ≥ 0`, and either it is beyond the reach
(`L² |g|² ≤ h²`) or it is one of the two sides. -/
def wallOk (s : Swing) (c : Wall) : Bool :=
  decide (0 ≤ c.2) &&
    (decide (s.L ^ 2 * len2 c.1 ≤ c.2 ^ 2) || c.1 == side1 s || c.1 == side2 s)

/-- How an obstacle is cleared: `none` when it is beyond reach; `some (j, k, m, m')` when the
line `m g_j + m' g_k` (from walls `j` and `k`) keeps it apart. -/
abbrev Witness := Option (Nat × Nat × Rat × Rat)

/-- **The test for one obstacle** (centre `d` seen from the bolt, radius `ρ` with the
spanner's half-width added). -/
def avoid (s : Swing) (walls : Array Wall) (d : Vec) (ρ : Rat) : Witness → Bool
  | none => decide ((s.L + ρ) ^ 2 ≤ len2 d)
  | some (j, k, m, m') =>
    let c := walls.getD j default
    let c' := walls.getD k default
    let W : Vec := (m * c.1.1 + m' * c'.1.1, m * c.1.2 + m' * c'.1.2)
    let H := m * c.2 + m' * c'.2
    decide (0 ≤ m) && decide (0 ≤ m') && decide (H < dot d W) &&
      decide (ρ ^ 2 * len2 W ≤ (dot d W - H) ^ 2)

/-- The coordinate along the sorting axis: `y` when `useY`, else `x`. -/
def pick (useY : Bool) (v : Vec) : Rat := if useY then v.2 else v.1

/-- The sorting coordinate of obstacle `k`. -/
def oc (useY : Bool) (obs : Array Obstacle) (k : Nat) : Rat :=
  pick useY ((obs.getD k default).x, (obs.getD k default).y)

/-- **What the checker computes**, as plain loops. The obstacles are sorted along one axis
(`y` when `useY`, else `x`) with radii
between 0 and `rmax`. For bolt `i`: the length and half-width are not negative, the swing turns
counterclockwise by at most half a turn, its walls are good, and the obstacles from `lo i` to
`hi i` (not included) pass the test with their witness; the obstacle just before `lo i` and the
one at `hi i` are beyond reach along that axis. -/
def checkB {n : Nat} (sw : Fin n → Swing) (obs : Array Obstacle) (useY : Bool) (rmax : Rat)
    (lo hi : Fin n → Nat) (walls : Fin n → Array Wall) (wit : Fin n → Nat → Witness) : Bool :=
  (List.range obs.size).all (fun k => !decide (k + 1 < obs.size) ||
      decide (oc useY obs k ≤ oc useY obs (k + 1))) &&
    obs.toList.all (fun o => decide (0 ≤ o.r) && decide (o.r ≤ rmax)) &&
    (List.finRange n).all fun i =>
      let s := sw i
      let reach := s.L + s.w + rmax
      let sx := pick useY (s.x, s.y)
      decide (0 ≤ s.L) && decide (0 ≤ s.w) && decide (0 ≤ cross s.a s.e) &&
        (walls i).toList.all (wallOk s) && decide (lo i ≤ hi i) && decide (hi i ≤ obs.size) &&
        (decide (lo i = 0) || decide (oc useY obs (lo i - 1) + reach ≤ sx)) &&
        (decide (hi i = obs.size) || decide (sx + reach ≤ oc useY obs (hi i))) &&
        (List.range' (lo i) (hi i - lo i)).all fun k =>
          let o := obs.getD k default
          avoid s (walls i) (rel s o) (o.r + s.w) (wit i k)

end Englib.SpannerSwing
