/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Linear.FloatInverse
public import Englib.Mechanical.Linkage.Defs

/-!
# Planar linkages: the search for the pieces of the motion

The checker follows the motion of a linkage itself (`Linkage.march`): from the position at the first
angle, piece after piece, it finds the joints with Newton's method, writes them as polynomials in
`t = tan (θ/2)`, and tries the check of `Linkage.Piece.ok` with exact fractions. When it fails, the
piece is made shorter. Nothing here is trusted: the pieces found are checked by `Linkage.chainOk`.

## Main definitions

* `Linkage.pieceAt`: one piece around a value of `t`.
* `Linkage.march`: the pieces of the whole motion, or the reason why it stops.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Linkage

open Approx TrigBounds

variable {n : Nat}

/-- A coordinate in floating point. -/
def Form.evalF (f : Form n) (c s : Float) (x : FloatArray) : Float := Id.run do
  let mut v := toFloat f.a + toFloat f.b * c + toFloat f.d * s
  for h : i in [0:n] do
    let e := f.e ⟨i, h.upper⟩
    if e ≠ 0 then v := v + toFloat e * x.get! i
  return v

/-- A quantity in floating point. -/
def Measure.valueF (c s : Float) (x : FloatArray) : Measure n → Float
  | .lin f => f.evalF c s x
  | .dot X₁ Y₁ X₂ Y₂ => X₁.evalF c s x * X₂.evalF c s x + Y₁.evalF c s x * Y₂.evalF c s x

/-- Its slope in the coordinate `j`, in floating point. -/
def Measure.slopeF (c s : Float) (x : FloatArray) (j : Fin n) : Measure n → Float
  | .lin f => toFloat (f.e j)
  | .dot X₁ Y₁ X₂ Y₂ =>
    toFloat (X₁.e j) * X₂.evalF c s x + toFloat (X₂.e j) * X₁.evalF c s x +
      (toFloat (Y₁.e j) * Y₂.evalF c s x + toFloat (Y₂.e j) * Y₁.evalF c s x)

/-- `cos θ` and `sin θ` from `t`, in the half-turn `odd`. -/
def turnF (odd : Bool) (t : Float) : Float × Float :=
  let g := if odd then -1.0 else 1.0
  (g * (1 - t * t) / (1 + t * t), g * 2 * t / (1 + t * t))

/-- Steps of Newton's method. -/
def newtonSteps : Nat := 12

/-- The inverse of the slopes of the equations. -/
def inverseF (S : System n) (c s : Float) (x : FloatArray) : Option FloatArray :=
  inverse n <| tab (n * n) fun k => if h : k / n < n ∧ k % n < n then
    (S.m ⟨k / n, h.1⟩).slopeF c s x ⟨k % n, h.2⟩ else 0

/-- Newton's method for the joints at `t`, from a guess: the joints and the inverse of the slopes.
-/
def newton (S : System n) (odd : Bool) (t : Float) (x : FloatArray) :
    Option (FloatArray × FloatArray) := do
  let (c, s) := turnF odd t
  let mut x := x
  for _ in [0:newtonSteps] do
    let Y ← inverseF S c s x
    let F := tab n fun k => if h : k < n then
      (S.m ⟨k, h⟩).valueF c s x - toFloat (S.v ⟨k, h⟩) else 0
    let d := mulVec n Y F
    let y := x
    x := tab n fun i => y.get! i - d.get! i
  let Y ← inverseF S c s x
  if x.toList.all Float.isFinite then some (x, Y) else none

/-- Degree of the polynomials of a piece. -/
def degree : Nat := 4

/-- Binary digits kept in the positions, and in the inverse. -/
def digits : Nat := 32

/-- The coefficients of `1 / (1 + (t₀ + δ)²)`. -/
def turnSeries (t : Float) : List Float := Id.run do
  let d := 1 + t * t
  let mut a := 0.0
  let mut b := 0.0
  let mut out : Array Float := #[]
  for k in [0:degree + 2] do
    let r := (if k == 0 then 1 else 0) - 2 * t * b - a
    a := b
    b := r / d
    out := out.push b
  return out.toList

/-- With tolerances, the smallest size of a joint, against the one that moves most. -/
def leastSize : Rat := 1 / 16

/-- With tolerances, the tube is this times as wide as they need in first order. -/
def tubeRoom : Float := 2.5

/-- With tolerances, the tube may at least be as wide as to add this to the factor. -/
def freeFactor : Float := 0.05

/-- A tube that takes in another one is this times as wide as it must be. -/
def tubeSlack : Float := 1.01

/-- One piece around `t₀`, for a guess of the joints there. -/
def pieceAt (S : System n) (odd : Bool) (t₀ h : Rat) (guess : FloatArray) : Option (Piece n) := do
  let t := toFloat t₀
  let (x, Y) ← newton S odd t guess
  let kx := places digits (max (top x) 1e-6)
  let ky := places digits (top Y)
  let Yq : Vector (Vector Rat n) n := Vector.ofFn fun i => Vector.ofFn fun k =>
    toRat ky (Y.get! (i * n + k))
  let u := (turnSeries t).map (toRat digits)
  let start : Vector Poly1 n := Vector.ofFn fun i => [toRat kx (x.get! i)]
  let base : Piece n := ⟨odd, t₀, h, u, fun i => start[i], fun i k => Yq[i][k], fun _ => 1, 0⟩
  -- The next coefficient of the joints makes the next coefficient of the equations 0.
  let mut poly := start
  for m in [1:degree + 1] do
    let old := poly
    let p := { base with x := fun i => old[i] }
    let r := tab n fun k => if hk : k < n then
      toFloat (((p.meas (S.m ⟨k, hk⟩)).getD m 0)) else 0
    let d := mulVec n Y r
    let new : Vector Poly1 n := Vector.ofFn fun i => old[i] ++ [toRat kx (-(d.get! i))]
    poly := new
  let final := poly
  -- With tolerances, each joint has a size of its own: how far they move it, the farther of its two
  -- coordinates (a thin tube along one of them would be left at once).
  let drift := tab n fun i => if h : i < n then
    toFloat (sumQ fun k => toRat ky (Y.get! (i * n + k)).abs * (S.tol k).abs) else 0
  let widths : Vector Rat n := Vector.ofFn fun i => if top drift > 0 then
    max leastSize (Approx.round 12 (max (drift.get! i) (drift.get! (i ^^^ 1)) / top drift)) else 1
  let p := { base with x := (fun i => final[i]), w := fun i => widths[i] }
  -- A tube size: the factor grows with it, from `q₀` at size 0.
  let q₀ := toFloat (p.factor S)
  let unit := max (top x) 1e-6 / 128
  let q₁ := toFloat ({ p with R := Approx.round 12 unit }.factor S)
  let slope := max ((q₁ - q₀) / unit) (1e-3 / unit)
  if q₀ < 0.5 then
    let R := (0.6 - q₀) / slope
    let need := toFloat (p.start S)
    return { p with R := Approx.round 12 (if S.exact then R else
      min R (max (tubeRoom * need) (freeFactor / slope))) }
  else none

/-- With tolerances, the piece `p` with a tube wide enough to take in the end of the piece `q`
before it. -/
def Piece.receive (p : Piece n) (S : System n) (q : Piece n) : Piece n :=
  if S.exact then p else
    let r := q.tight S
    let need := Piece.maxOver fun i =>
      ((evalQ q.h (q.x i) - evalQ (-p.h) (p.x i)).abs + r * q.w i) / p.w i
    if need ≤ p.R then p else { p with R := Approx.round 12 (toFloat need * tubeSlack) }

/-- Why the search stopped. -/
inductive Stop where
  /-- No position of the joints was found, or the equations are nearly singular there. -/
  | stuck (odd : Bool) (t : Rat)
  /-- A limit is broken: its number, its value, and where. -/
  | broken (odd : Bool) (t : Rat) (limit : Nat) (value : Rat)
  /-- A limit is nearly reached: its number and where. -/
  | tight (odd : Bool) (t : Rat) (limit : Nat)

/-- The first limit that fails on a piece. -/
def Piece.firstBad (p : Piece n) (S : System n) (Ls : List (Limit n)) : Option Nat :=
  let r := p.tight S
  let r' := if S.exact then 0 else p.remainder S r
  Ls.findIdx? fun l => !p.limitOk (p.limitError S r r' l.m) l

/-- The value of a limit's quantity in the middle of a piece, when it is surely outside. -/
def Piece.outside (p : Piece n) (S : System n) (l : Limit n) : Option Rat :=
  let v := evalQ 0 (p.meas l.m)
  let r := p.tight S
  let e := p.limitError S r (if S.exact then 0 else p.remainder S r) l.m
  let high := match l.hi with
    | some hi => decide (hi < v - e)
    | none => false
  let low := match l.lo with
    | some lo => decide (v + e < lo)
    | none => false
  if high || low then some v else none

/-- The joints at the end of a piece, in floating point. -/
def Piece.endF (p : Piece n) : FloatArray :=
  tab n fun i => if h : i < n then toFloat (evalQ p.h (p.x ⟨i, h⟩)) else 0

/-- Half the width of the first piece. -/
def firstHalf : Rat := 1 / 16

/-- Half the width of the widest piece. -/
def widest : Rat := 1 / 4

/-- The same where the joints must be followed closely: for paths and accelerations. -/
def closeWidth : Rat := 1 / 16

/-- Pieces allowed. -/
def maxPieces : Nat := 4000

/-- A piece is not made narrower than this. -/
def narrowest : Rat := 1 / 2 ^ 20

/-- **Follow the motion** from `t` in the half-turn number `k` to `tEnd` in the half-turn `kEnd`, in
pieces of half width at most `wide`. When the turn is `closed`, the last piece must lead back into
the first one. -/
def march (S : System n) (Ls : List (Limit n)) (wide : Rat) (closed : Bool) (kEnd : Nat)
    (tEnd : Rat) :
    (fuel k : Nat) → (t h : Rat) → (x : FloatArray) → (prev : Option (Piece n)) →
      Array (Piece n) → Except Stop (Array (Piece n))
  | 0, k, t, _, _, _, _ => .error (.stuck (k % 2 == 1) t)
  | fuel + 1, k, t, h, x, prev, out =>
    let odd := k % 2 == 1
    let stop := if k = kEnd then tEnd else 1
    if t ≥ stop then
      if k ≥ kEnd then .ok out else march S Ls wide closed kEnd tEnd fuel (k + 1) (-1) h x prev out
    else
      let h := min h ((stop - t) / 2)
      let shorter := fun (why : Stop) =>
        if h ≤ narrowest then .error why
        else march S Ls wide closed kEnd tEnd fuel k t (h / 2) x prev out
      match pieceAt S odd (t + h) h x with
      | none => shorter (.stuck odd t)
      | some p =>
        let p := match prev with
          | some q => p.receive S q
          | none => p
        if !p.tubeOk S then shorter (.stuck odd t)
        else if !(match prev with | some q => q.joins S p | none => true) then
          shorter (.stuck odd t)
        else if closed && k == kEnd && decide (t + 2 * h = tEnd ∧ narrowest < h) &&
            !(out[0]?.all fun q => p.joins S q) then shorter (.stuck odd t)
        else match p.firstBad S Ls with
          | some i =>
            match Ls[i]? with
            | some l => match p.outside S l with
              | some v => .error (.broken odd p.t₀ i v)
              | none => shorter (.tight odd t i)
            | none => shorter (.tight odd t i)
          | none =>
            march S Ls wide closed kEnd tEnd fuel k (t + 2 * h) (min (2 * h) wide) p.endF (some p)
              (out.push p)

end Linkage

end Englib
