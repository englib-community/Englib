/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Linkage.Force.Defs

/-!
# Wanted paths and extreme positions of a mechanism: definitions

What a checker runs: a point of a mechanism stays near a wanted path, and a quantity reaches its
extreme value within a range of crank angles. The theorems are in `Englib.Mechanical.Linkage.Path`.
Imports only `Init`.

## Main definitions

* `Linkage.gap`: cut a range until a test passes on every part.
* `Linkage.Path`, `Linkage.Path.near`: a wanted path, and the test on a part of a piece.
* `Linkage.Reach`, `Linkage.Reach.outside`: an extreme value, and the test that it is not passed
  outside its range of angles.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Linkage

variable {n : Nat}

/-- Cut the range from `lo` to `hi` in halves, at most `depth` times, until the test `f d h` passes
on every part `|δ − d| ≤ h`. The answer is the middle of a part where it does not, or `none`. -/
def gap (f : Rat → Rat → Bool) : (depth : Nat) → (lo hi : Rat) → Option Rat
  | depth, lo, hi =>
    if f ((lo + hi) / 2) ((hi - lo) / 2) then none else match depth with
      | 0 => some ((lo + hi) / 2)
      | depth + 1 => match gap f depth lo ((lo + hi) / 2) with
        | some d => some d
        | none => gap f depth ((lo + hi) / 2) hi

/-- A part is cut at most this often. -/
def pathDepth : Nat := 12

/-- `|p(δ)| ≤ bnd` away from its first coefficient: the lowest and the highest value of `p`, with an
error `e`, wherever `|δ| ≤ h`. -/
def rangeP (h : Rat) (p : Poly1) (e : Rat) : Rat × Rat :=
  let a := p.getD 0 0
  let r := h * bnd h (p.drop 1) + e
  (a - r, a + r)

/-- The angle of the crank in degrees on the part `|δ − d| ≤ h`, near a polynomial. -/
def Piece.angleOn (p : Piece n) (k : Nat) (d : Rat) : Poly1 :=
  addP [180 * k] (shiftP d p.angleP)

/-- The whole turns by which the angle of the crank may differ from an angle asked for. -/
def turns : List Int := [-2, -1, 0, 1]

/-- The error of a quantity on a piece. -/
def Piece.valueError (p : Piece n) (S : System n) (m : Measure n) : Rat :=
  let r := p.tight S
  p.limitError S r (if S.exact then 0 else p.remainder S r) m

/-- A corner of a wanted path: the angle of the crank there (degrees) and the place. For a path
without angles, the angle is not used. -/
structure Corner where
  /-- Angle of the crank. -/
  φ : Rat
  /-- Abscissa. -/
  x : Rat
  /-- Ordinate. -/
  y : Rat

/-- A wanted path of a point: straight from each corner to the next. -/
structure Path (n : Nat) where
  /-- Abscissa of the point. -/
  x : Form n
  /-- Ordinate of the point. -/
  y : Form n
  /-- The straight parts. -/
  parts : List (Corner × Corner)
  /-- The point must be at the place that belongs to the angle of the crank, not only near the
  path. -/
  timed : Bool
  /-- The largest distance allowed. -/
  tol : Rat
  /-- The path is asked from this angle of the crank on (degrees). -/
  a : Rat
  /-- To this one. -/
  b : Rat

/-- Binary digits of the place on a straight part. -/
def placeDigits : Nat := 24

/-- A number rounded down to `placeDigits`. -/
def coarse (x : Rat) : Rat := (x * 2 ^ placeDigits).floor / 2 ^ placeDigits

/-- The point near `(px, py)`, with the error `e`, stays within `tol` of the place `A + s (B − A)`,
for the polynomial `s`. -/
def nearPlace (h : Rat) (px py : Poly1) (e tol : Rat) (A B : Corner) (s : Poly1) : Bool :=
  let ux := addP px (addP [-A.x] (smulP (A.x - B.x) s))
  let uy := addP py (addP [-A.y] (smulP (A.y - B.y) s))
  decide (e ≤ tol) && below h (addP (mulP ux ux) (mulP uy uy)) ((tol - e) ^ 2)

/-- The place on a straight part nearest to a point that moves near `(px, py)`: at most linear in
`δ`, and from 0 to 1. Not trusted. -/
def footOn (h : Rat) (px py : Poly1) (A B : Corner) : Poly1 :=
  let u := B.x - A.x
  let v := B.y - A.y
  let l := u * u + v * v
  let at_ := fun (k : Nat) => coarse (((px.getD k 0) * u + (py.getD k 0) * v) / l)
  let s := at_ 0 - coarse ((A.x * u + A.y * v) / l)
  let t := at_ 1
  let r := h * t.abs
  if 0 ≤ s - r ∧ s + r ≤ 1 then [s, t] else [max 0 (min 1 s)]

/-- The place stays on the straight part. -/
def onPart (h : Rat) (s : Poly1) : Bool :=
  let r := rangeP h s 0
  decide (0 ≤ r.1) && decide (r.2 ≤ 1)

/-- Square of the distance from a point to its foot on a straight part. -/
def footDistance (px py : Rat) (A B : Corner) : Rat :=
  let s := (footOn 0 [px] [py] A B).getD 0 0
  (px - A.x - s * (B.x - A.x)) ^ 2 + (py - A.y - s * (B.y - A.y)) ^ 2

/-- The straight part nearest to a point. Not trusted. -/
def nearestPart (px py : Rat) : List (Corner × Corner) → Option (Corner × Corner)
  | [] => none
  | c :: cs => match nearestPart px py cs with
    | none => some c
    | some c' =>
      if footDistance px py c.1 c.2 ≤ footDistance px py c'.1 c'.2 then some c else some c'

namespace Path

variable (W : Path n)

/-- The test for one straight part `c` of a path with an angle at each corner, `z` whole turns off:
`φ` is near the angle of the crank, which lies in the range `r`. -/
def partOk (p : Piece n) (px py φ : Poly1) (r : Rat × Rat) (e h : Rat) (z : Int)
    (c : Corner × Corner) : Bool :=
  decide (r.2 - 360 * z < c.1.φ) || decide (c.2.φ < r.1 - 360 * z) ||
    let q := 1 / (c.2.φ - c.1.φ)
    decide (c.1.φ < c.2.φ) &&
      nearPlace h px py
        (e + ((c.2.x - c.1.x).abs + (c.2.y - c.1.y).abs) * (q * p.angleError)) W.tol c.1 c.2
        (smulP q (addP [-360 * z - c.1.φ] φ))

/-- The test for a path without angles: the point stays near the nearest straight part. -/
def someOk (px py : Poly1) (e h : Rat) : Bool :=
  match nearestPart (px.getD 0 0) (py.getD 0 0) W.parts with
  | none => false
  | some (A, B) =>
    let s := footOn h px py A B
    W.parts.any (fun c => decide (c.1.x = A.x ∧ c.1.y = A.y ∧ c.2.x = B.x ∧ c.2.y = B.y)) &&
      onPart h s && nearPlace h px py e W.tol A B s

/-- The test of a wanted path on the part `|δ − d| ≤ h` of a piece; `e` is the error of the place of
the point, its two coordinates added up. -/
def near (p : Piece n) (k : Nat) (e : Rat) (d h : Rat) : Bool :=
  let px := shiftP d (p.form W.x)
  let py := shiftP d (p.form W.y)
  let φ := p.angleOn k d
  let r := rangeP h φ p.angleError
  decide (0 ≤ h ∧ d.abs + h ≤ p.h) &&
  turns.all fun z =>
    decide (r.2 - 360 * z < W.a) || decide (W.b < r.1 - 360 * z) ||
    if W.timed then W.parts.all (W.partOk p px py φ r e h z) else W.someOk px py e h

/-- The parts follow each other: each ends at the place, and at the angle, where the next begins. -/
def linked : List (Corner × Corner) → Bool
  | c :: c' :: cs =>
    decide (c.2.φ = c'.1.φ ∧ c.2.x = c'.1.x ∧ c.2.y = c'.1.y) && linked (c' :: cs)
  | _ => true

/-- A path that can be asked: it has parts, the angles are in order, and with angles at its corners
it goes from the first angle to the last. -/
def ok : Bool :=
  !W.parts.isEmpty && linked W.parts && decide (0 ≤ W.tol ∧ 0 ≤ W.a ∧ W.a < W.b ∧ W.b ≤ 720) &&
    (!W.timed || (W.parts.head?.any (fun c => decide (c.1.φ = W.a)) &&
      W.parts.getLast?.any fun c => decide (c.2.φ = W.b)))

/-- The error of the place of the point on a piece, its two coordinates added up. -/
def error (S : System n) (p : Piece n) : Rat :=
  p.valueError S (.lin W.x) + p.valueError S (.lin W.y)

/-- Where the point leaves the wanted path, or nothing: the piece and the place in it. -/
def leaves (S : System n) (ps : List (Nat × Piece n)) : Option (Nat × Piece n × Rat) :=
  ps.findSome? fun (k, p) =>
    let e := W.error S p
    (gap (W.near p k e) pathDepth (-p.h) p.h).map (k, p, ·)

end Path

/-- An extreme value: a quantity passes a bound within a range of crank angles, and nowhere else. -/
structure Reach (n : Nat) where
  /-- What holds somewhere in the range: the bound is reached. -/
  up : Limit n
  /-- What holds everywhere outside: the bound is not passed. -/
  down : Limit n
  /-- First angle of the range (degrees). -/
  a : Rat
  /-- Last angle. -/
  b : Rat

/-- A limit holds on the part `|δ − d| ≤ h` of a piece, when `e` is the error of the quantity. -/
def Piece.limitOn (p : Piece n) (e : Rat) (l : Limit n) (d h : Rat) : Bool :=
  let v := shiftP d (p.meas l.m)
  decide (0 ≤ h ∧ d.abs + h ≤ p.h) &&
  (match l.hi with
    | some hi => below h v (hi - e)
    | none => true) &&
  (match l.lo with
    | some lo => below h (smulP (-1) v) (-lo - e)
    | none => true)

namespace Reach

variable (R : Reach n)

/-- The whole part of a piece lies in the range of angles. -/
def inside (p : Piece n) (k : Nat) (d h : Rat) : Bool :=
  let r := rangeP h (p.angleOn k d) p.angleError
  turns.any fun z => decide (R.a ≤ r.1 - 360 * z) && decide (r.2 - 360 * z ≤ R.b)

/-- Points of a piece at which the bound may be reached. -/
def tries : Nat := 65

/-- The bound is reached at one of the points tried in the range. -/
def reached (S : System n) (ps : List (Nat × Piece n)) : Bool :=
  ps.any fun (k, p) => (List.range tries).any fun i =>
    let d := p.h * (2 * i - (tries - 1 : Nat)) / (tries - 1 : Nat)
    R.inside p k d 0 && p.limitOn (p.valueError S R.up.m) R.up d 0

/-- Where the bound may be passed outside the range, or nothing. -/
def outside (S : System n) (ps : List (Nat × Piece n)) : Option (Nat × Piece n × Rat) :=
  ps.findSome? fun (k, p) =>
    let e := p.valueError S R.down.m
    (gap (fun d h => R.inside p k d h || p.limitOn e R.down d h) pathDepth (-p.h) p.h).map
      (k, p, ·)

end Reach

end Linkage

end Englib
