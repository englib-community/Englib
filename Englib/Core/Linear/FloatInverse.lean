/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig.Defs

/-!
# Approximate inverses in floating point, for searches that are not trusted

Some checkers find their own proof: they need an approximate inverse of a matrix, or other numbers
that are only a good guess, and then check with exact fractions that the guess is good enough. This
module computes such guesses with floating-point numbers. Nothing is proved about them, and no
theorem depends on them: a bad guess makes a check fail, never pass wrongly.

## Main definitions

* `Approx.toRat`, `Approx.places`: a floating-point number as a fraction with a given number of
  binary places.
* `Approx.inverse`: the inverse of a square matrix, by elimination with row exchanges.
* `Approx.mul`: the product of two square matrices.
* `Approx.growth`: a positive vector that a matrix without negative entries stretches evenly.

## Tags

floating point, matrix inverse, search

## Summary

- Contents: approximate inverses in floating point, for searches that are checked afterwards
- Results: none (untrusted search)
-/

@[expose] public section

namespace Englib

namespace Approx

/-- The multiple of `2⁻ᵏ` nearest to `x` (0 if `x` is not a number). -/
def toRat (k : Int) (x : Float) : Rat :=
  let m : Int := (x.scaleB k).round.toInt64.toInt
  if 0 ≤ k then mkRat m (2 ^ k.toNat) else ((m * 2 ^ (-k).toNat : Int) : Rat)

/-- The number of binary places that keeps `bits` binary digits of a number of size `top`. -/
def places (bits : Nat) (top : Float) : Int :=
  if top > 0 && top.isFinite then (bits : Int) - top.log2.ceil.toInt64.toInt else bits

/-- `x` times `2ᵏ`, the given unit, rounded to a whole number. -/
def toInt (unit : Int) (x : Float) : Int :=
  let y := x.scaleB unit.natAbs.log2
  -- Numbers above 2⁶² are cut to 62 binary digits first.
  let e : Int := if y.abs < 1e18 then 0 else y.abs.log2.ceil.toInt64.toInt - 60
  (y.scaleB (-e)).round.toInt64.toInt * 2 ^ e.toNat

/-- The largest absolute value. -/
def top (a : FloatArray) : Float := a.foldl (fun m x => max m x.abs) 0

/-- `x` rounded to `bits` binary digits. -/
def round (bits : Nat) (x : Float) : Rat := toRat (places bits x.abs) x

/-- The array `f 0, …, f (m − 1)`. -/
def tab (m : Nat) (f : Nat → Float) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity m
  for i in [0:m] do a := a.push (f i)
  return a

/-- The product of two `n × n` matrices stored row by row. -/
def mul (n : Nat) (a b : FloatArray) : FloatArray := Id.run do
  let mut c := tab (n * n) fun _ => 0
  for i in [0:n] do
    for k in [0:n] do
      let x := a.get! (i * n + k)
      if x != 0 then
        for j in [0:n] do
          c := c.set! (i * n + j) (c.get! (i * n + j) + x * b.get! (k * n + j))
  return c

/-- The product of an `n × n` matrix with a vector. -/
def mulVec (n : Nat) (a x : FloatArray) : FloatArray := tab n fun i => Id.run do
  let mut s := 0
  for j in [0:n] do s := s + a.get! (i * n + j) * x.get! j
  return s

/-- The inverse of an `m × m` matrix stored row by row (`none` when no pivot is found). -/
def inverse (m : Nat) (a : FloatArray) : Option FloatArray := Id.run do
  let mut a := a
  let mut b := tab (m * m) fun k => if k / m == k % m then 1 else 0
  for c in [0:m] do
    let mut p := c
    let mut best := 0.0
    for r in [c:m] do
      let x := (a.get! (r * m + c)).abs
      if x > best then
        best := x
        p := r
    if !(best > 0) then return none
    if p != c then
      for k in [0:m] do
        let x := a.get! (c * m + k)
        a := (a.set! (c * m + k) (a.get! (p * m + k))).set! (p * m + k) x
        let y := b.get! (c * m + k)
        b := (b.set! (c * m + k) (b.get! (p * m + k))).set! (p * m + k) y
    let d := 1 / a.get! (c * m + c)
    for k in [0:m] do
      a := a.set! (c * m + k) (a.get! (c * m + k) * d)
      b := b.set! (c * m + k) (b.get! (c * m + k) * d)
    for r in [0:m] do
      if r != c then
        let f := a.get! (r * m + c)
        if f != 0 then
          for k in [0:m] do
            a := a.set! (r * m + k) (a.get! (r * m + k) - f * a.get! (c * m + k))
            b := b.set! (r * m + k) (b.get! (r * m + k) - f * b.get! (c * m + k))
  if b.toList.all Float.isFinite then return some b else return none

/-- Steps of `growth`. -/
def growthSteps : Nat := 25

/-- The smallest entry of the starting vector of `growth`, compared with its largest: far smaller
entries would ask for more digits than the matrix has. -/
def growthFloor : Float := 1e-4

/-- A positive vector that the matrix `a` (no negative entry) stretches by nearly the same factor in
every row: repeated products, starting from `v`, with a small part of `v` kept. -/
def growth (n : Nat) (a v : FloatArray) : FloatArray := Id.run do
  let norm := fun (x : FloatArray) => let t := top x; tab n fun i => x.get! i / t
  let v := tab n fun i => (v.get! i).abs
  let v := if top v > 0 then norm v else tab n fun _ => 1
  let v := tab n fun i => max (v.get! i) growthFloor
  let mut w := v
  for _ in [0:growthSteps] do
    let u := mulVec n a w
    if !(top u > 0) then return v
    let u := norm u
    w := tab n fun i => u.get! i + 0.02 * v.get! i
  return w

/-- The largest factor by which `a` stretches `w`, over the rows. -/
def stretch (n : Nat) (a w : FloatArray) : Float :=
  let u := mulVec n a w
  top (tab n fun i => u.get! i / w.get! i)

end Approx

end Englib
