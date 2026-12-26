/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs

/-!
# Lines below and above smooth functions: definitions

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

/-! ### The exponential, the reciprocal, the sine and cosine -/

/-- `q` rounded up to a multiple of `2^(−lineBits)`. -/
def ceilL (q : Rat) : Rat := -floorL (-q)

/-- A line above `e^z` on `[a, b]`, from `P ≥ e^a` and `Q ≥ e^b`: about the chord. The exponential
is convex, so any line that is above it at the ends is above it between them. -/
def expAbove (P Q a b : Rat) : Rat × Rat :=
  let s := if a < b then floorL ((Q - P) / (b - a)) else 0
  (s, ceilL (max (P - s * a) (Q - s * b)))

/-- A lower bound of `e^t (1 + e − t)`, the tangent at `t`, for `e^t` in `[P, Q]`. -/
def expTangent (P Q t e : Rat) : Rat := min (P * (1 + e - t)) (Q * (1 + e - t))

/-- A line below `e^z` on `[a, b]`, from `e^t` in `[P, Q]`: about the tangent at `t`. -/
def expBelow (P Q t a b : Rat) : Rat × Rat :=
  let s := floorL P
  (s, floorL (min (expTangent P Q t a - s * a) (expTangent P Q t b - s * b)))

/-- **Lines around the exponential** on `[l, u]`. -/
def expLines (l u : Rat) : Lines :=
  let t := floorL ((l + u) / 2)
  let p := expBelow (expDn t) (expUp t) t l u
  let q := expAbove (expUp l) (expUp u) l u
  ⟨p.1, p.2, q.1, q.2⟩

/-- Lines around `1 / z` on `[l, u]`, `l > 0`: about the tangent at the middle and the chord. -/
def recipPos (l u : Rat) : Lines :=
  let t := (l + u) / 2
  let s := floorL (-1 / (t * t))
  let v (e : Rat) := 2 / t - e / (t * t) - s * e
  let c := floorL (-1 / (l * u))
  ⟨s, floorL (min (v l) (v u)), c, ceilL (max (1 / l - c * l) (1 / u - c * u))⟩

/-- **Lines around the reciprocal** on `[l, u]`, which leaves out 0 (`none` otherwise); below 0 from
`1 / z = −(1 / (−z))`. -/
def recipLines (l u : Rat) : Option Lines :=
  if 0 < l then some (recipPos l u)
  else if u < 0 then
    let r := recipPos (-u) (-l)
    some ⟨r.c, -r.d, r.a, -r.b⟩
  else none

/-- A line below the function of some samples, within `h` of one of them: the slope is that of the
chord, or that at a sample if this line is higher at `m`, by more than what the cells lose. Any
slope is true. -/
def trigBelow (h m : Rat) (ps : List TrigLine.Sample) : Rat × Rat :=
  let chord := match ps.head?, ps.getLast? with
    | some p, some q => if p.t < q.t then (q.v - p.v) / (q.t - p.t) else 0
    | _, _ => 0
  let line (s : Rat) : Rat × Rat := let s := floorL s; (s, floorL (TrigLine.lowConst s h ps))
  ps.foldl (fun r p =>
    let q := line p.a
    if r.1 * m + r.2 + h * h / 2 < q.1 * m + q.2 then q else r) (line chord)

/-- Lines around a function, from its samples `f` and those `g` of the function with its sign
changed. -/
def trigLines (f g : TrigLine.Angle → TrigLine.Sample) (l u : Rat) : Lines :=
  let ps := TrigLine.angles l u
  let h := TrigLine.half l u
  let p := trigBelow h ((l + u) / 2) (ps.map f)
  let q := trigBelow h ((l + u) / 2) (ps.map g)
  ⟨p.1, p.2, -q.1, -q.2⟩

/-- **Lines around the sine** on `[l, u]`. -/
def sinLines (l u : Rat) : Lines := trigLines TrigLine.sinS TrigLine.negSinS l u

/-- **Lines around the cosine** on `[l, u]`. -/
def cosLines (l u : Rat) : Lines := trigLines TrigLine.cosS TrigLine.negCosS l u

/-- The lines moved apart by `e`. -/
def Lines.widen (r : Lines) (e : Rat) : Lines := ⟨r.a, r.b - e, r.c, r.d + e⟩

end SmoothLine

end NeuralNet

end Englib
