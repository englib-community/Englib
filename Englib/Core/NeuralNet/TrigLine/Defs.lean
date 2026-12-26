/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig.Defs

/-!
# Lines below and above the sine and cosine: definitions

The definitions of `Englib.Core.NeuralNet.TrigLine` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace TrigLine

open TrigBounds (sinCosQ)

/-- What is known of a function at a point `t`: a number below its value, and bounds of its
derivative. -/
structure Sample where
  /-- The point. -/
  t : Rat
  /-- A lower bound of the value there. -/
  v : Rat
  /-- A lower bound of the derivative there. -/
  a : Rat
  /-- An upper bound of the derivative there. -/
  b : Rat
  deriving Repr, Inhabited

/-- The number of equal cells that an interval is cut into. The bounds are off by about the square
of its length over `8 · cells²`: a choice between speed and precision. -/
def cells : Nat := 8

/-- Half the length of a cell of `[l, u]`. -/
def half (l u : Rat) : Rat := (u - l) / (2 * cells : Nat)

/-- The middles of the cells of `[l, u]`. -/
def mids (l u : Rat) : List Rat :=
  (List.range cells).map fun k => l + (2 * k + 1 : Nat) * half l u

/-- A number `k` with `s z + k ≤ f(z)` within `h` of the sample, for a function `f` whose
derivative changes at most as fast as its argument. -/
def sampleConst (s h : Rat) (p : Sample) : Rat :=
  p.v - s * p.t - max (s - p.a) (p.b - s) * h - h * h / 2

/-- The least of `sampleConst` over some samples: `s z + k ≤ f(z)` within `h` of any of them. -/
def lowConst (s h : Rat) : List Sample → Rat
  | [] => 0
  | p :: ps => ps.foldl (fun m q => min m (sampleConst s h q)) (sampleConst s h p)

/-- A point with bounds of its sine and of its cosine: values and errors. -/
abbrev Angle := Rat × (Rat × Rat) × Rat × Rat

/-- The middles of the cells, with their sines and cosines. -/
def angles (l u : Rat) : List Angle := (mids l u).map fun t => (t, sinCosQ t)

/-- The sample of the sine. -/
def sinS (p : Angle) : Sample :=
  ⟨p.1, p.2.1.1 - p.2.1.2, p.2.2.1 - p.2.2.2, p.2.2.1 + p.2.2.2⟩

/-- The sample of the sine with its sign changed. -/
def negSinS (p : Angle) : Sample :=
  ⟨p.1, -(p.2.1.1 + p.2.1.2), -(p.2.2.1 + p.2.2.2), -(p.2.2.1 - p.2.2.2)⟩

/-- The sample of the cosine. -/
def cosS (p : Angle) : Sample :=
  ⟨p.1, p.2.2.1 - p.2.2.2, -(p.2.1.1 + p.2.1.2), -(p.2.1.1 - p.2.1.2)⟩

/-- The sample of the cosine with its sign changed. -/
def negCosS (p : Angle) : Sample :=
  ⟨p.1, -(p.2.2.1 + p.2.2.2), p.2.1.1 - p.2.1.2, p.2.1.1 + p.2.1.2⟩

/-- A lower bound of the function of the samples `f` over `[l, u]`, at least `−1`. -/
def low (f : Angle → Sample) (l u : Rat) : Rat :=
  max (-1) (lowConst 0 (half l u) ((angles l u).map f))

/-- A lower bound of the sine over `[l, u]`. -/
def sinLow (l u : Rat) : Rat := low sinS l u

/-- An upper bound of the sine over `[l, u]`. -/
def sinHigh (l u : Rat) : Rat := -low negSinS l u

/-- A lower bound of the cosine over `[l, u]`. -/
def cosLow (l u : Rat) : Rat := low cosS l u

/-- An upper bound of the cosine over `[l, u]`. -/
def cosHigh (l u : Rat) : Rat := -low negCosS l u

end TrigLine

end NeuralNet

end Englib
