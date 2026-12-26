/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs

/-!
# Lines below and above the sigmoid and tanh: definitions

The definitions of `Englib.Core.NeuralNet.SmoothLine` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace SmoothLine

/-- Two lines, `a z + b` below a function and `c z + d` above it. -/
structure Lines where
  /-- The slope of the line below. -/
  a : Rat
  /-- Its value at 0. -/
  b : Rat
  /-- The slope of the line above. -/
  c : Rat
  /-- Its value at 0. -/
  d : Rat
  deriving Repr, Inhabited

/-- A lower bound at `e ≤ 0` of the tangent of the sigmoid at `t ≤ 0`, minus `s e`. -/
def tangentAt (s t e : Rat) : Rat :=
  let p := sigLo t
  let q := sigHi t
  p + min (p * (1 - p) * (e - t)) ((if q ≤ 1 / 2 then q * (1 - q) else 1 / 4) * (e - t)) - s * e

/-- A number `k` such that `s z + k` is below the sigmoid on `[l, u]`, for **any** `s` and any `t`,
used if it is at most 0. Where `z ≤ 0` the sigmoid is convex, so above its tangent at `t`; where
`z ≥ 0` it is concave, so above its chords. Either way the difference is least at an end. -/
def sigConst (s t l u : Rat) : Rat :=
  let t := min t 0
  if 0 ≤ l then min (sigLo l - s * l) (sigLo u - s * u)
  else
    let k := min (tangentAt s t l) (tangentAt s t (min u 0))
    if 0 < u then min k (sigLo u - s * u) else k

/-- The bits after the point of the slopes and constants. -/
def lineBits : Nat := 40

/-- `q` rounded down to a multiple of `2^(−lineBits)`. -/
def floorL (q : Rat) : Rat := ((q * 2 ^ lineBits).floor : Rat) / 2 ^ lineBits

/-! The choice of a line uses quick approximations: no proof depends on them. -/

/-- Beyond this size of its argument, the quick sigmoid takes the value there. -/
def quickMax : Rat := 30

/-- About `1 / (1 + e^(−z))`: `e^y = (e^(y / 2^10))^(2^10)`, with four terms of its series, in
integers. -/
def quickSig (z : Rat) : Rat :=
  let one : Int := 2 ^ 60
  let y : Int := (-(max (-quickMax) (min quickMax z)) * 2 ^ 50).floor
  let s := one + y * (one + y * (one + y * (one + y / 4) / (3 * one)) / (2 * one)) / one
  let e := (List.range 10).foldl (fun (v : Int) _ => v * v / one) s
  floorL (1 / (1 + (e : Rat) / one))

/-- About the slope of the sigmoid at `z`. -/
def quickSlopeAt (z : Rat) : Rat := let p := quickSig z; p * (1 - p)

/-- The number of halvings in the search of a tangent. -/
def halvings : Nat := 12

/-- A point `t ≤ 0` between `lo`, whose tangent passes below the point `(u, v)`, and `hi`: as far
right as possible, by halving. -/
def tangentTo (u v : Rat) : Nat → Rat → Rat → Rat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let m := floorL ((lo + hi) / 2)
    if quickSig m + quickSlopeAt m * (u - m) ≤ v then tangentTo u v n m hi
    else tangentTo u v n lo m

/-- The slope of a line below the sigmoid on `[l, u]`, and the point of its tangent: a chord where
the sigmoid is concave; the tangent at the middle where it is convex; across 0, the line through the
upper end that touches the curve, or the chord if it would touch it before `l`. -/
def slopePoint (l u : Rat) : Rat × Rat :=
  let chord := if l < u then (quickSig u - quickSig l) / (u - l) else 0
  if 0 ≤ l then (chord, 0)
  else if u ≤ 0 then (quickSlopeAt ((l + u) / 2), (l + u) / 2)
  else
    let v := quickSig u
    let a := max l (-u)
    if quickSig a + quickSlopeAt a * (u - a) ≤ v then
      let t := tangentTo u v halvings a 0
      (quickSlopeAt t, t)
    else (chord, l)

/-- A line `s z + k` below the sigmoid on `[l, u]`. -/
def sigBelow (l u : Rat) : Rat × Rat :=
  let r := slopePoint l u
  let s := floorL r.1
  (s, floorL (sigConst s r.2 l u))

/-- **Lines around the sigmoid** on `[l, u]`: the one above comes from `σ(z) = 1 − σ(−z)`. -/
def sigLines (l u : Rat) : Lines :=
  let p := sigBelow l u
  let q := sigBelow (-u) (-l)
  ⟨p.1, p.2, q.1, 1 - q.2⟩

/-- **Lines around tanh** on `[l, u]`, from `tanh z = 2 σ(2 z) − 1`. -/
def tanhLines (l u : Rat) : Lines :=
  let r := sigLines (2 * l) (2 * u)
  ⟨4 * r.a, 2 * r.b - 1, 4 * r.c, 2 * r.d - 1⟩

/-- The lines moved apart by `e`. -/
def Lines.widen (r : Lines) (e : Rat) : Lines := ⟨r.a, r.b - e, r.c, r.d + e⟩

end SmoothLine

end NeuralNet

end Englib
