/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Lanes.Defs

/-!
# Backward bounds of many linear forms in one sweep: definitions

The definitions of `Englib.Core.NeuralNet.Sweep` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Sweep

open Lanes (Masks masks split capOf lanes join)

/-! ### Sizes

Choices of the program: any values give true bounds. A lane holds a coefficient times a weight, so
`laneBits` leaves about 40 bits for the size of the numbers and of the sums. -/

/-- The bits of a lane: two machine words. -/
def laneBits : Nat := 128

/-- The bits of a lane when the coefficients are too large for `laneBits`. -/
def wideBits : Nat := 192

/-- The bits after the point of the weights, and of the coefficients when a sweep uses them. -/
def fracBits : Nat := 44

/-- The sizes of coefficients told apart, in bits: from `2^2` to `2^30`. A close bound of the
coefficients leaves more room in the lanes. -/
def sizeBits : List Nat := [2, 5, 9, 14, 21, 30].map (fracBits + ·)

/-- How many forms a sweep bounds together: with more, the processor's caches no longer hold the
numbers. -/
def together : Nat := 256

/-! ### Rows of terms

A large network has millions of weights, so a row keeps no object for each: an index and a weight
are two short numbers in two arrays. Rows that read the same entries share the first array, and rows
with the same weights, such as those of a convolution, the second. -/

/-- An integer as a natural number: twice its size, plus 1 if it is below 0. Lean keeps a natural
number below `2^63` in place, and an integer only below `2^31`. -/
def encode (w : Int) : Nat := 2 * w.natAbs + if w < 0 then 1 else 0

/-- The integer that `encode` made a natural number of. -/
def decode (n : Nat) : Int := if n % 2 = 0 then (n / 2 : Nat) else -((n / 2 : Nat) : Int)

/-- Terms `w · z_i`: the indices `i`, and the weights `w` (`encode`). -/
structure Row where
  /-- The indices. -/
  ix : Array Nat := #[]
  /-- The weights. -/
  ws : Array Nat := #[]
  deriving Inhabited

/-- The terms of a row, as pairs. -/
def Row.terms (r : Row) : Array (Nat × Int) :=
  (Array.range r.ws.size).map fun i => (r.ix.getD i 0, decode (r.ws.getD i 0))

/-- The row with the given terms. -/
def Row.of (ts : Array (Nat × Int)) : Row := ⟨ts.map (·.1), ts.map fun p => encode p.2⟩

/-! ### Values between linear forms -/

/-- **A value between two linear forms of earlier values**, in integers over `2^fracBits`: value
`k` satisfies `c + Σ lo · z ≤ 2^fracBits z_k` and `d + Σ ng · z ≤ −2^fracBits z_k`. -/
structure Cell where
  /-- Added to the indices of the terms. -/
  s : Nat := 0
  /-- The terms of the form below the value. -/
  lo : Row := {}
  /-- The terms of the form below its opposite. -/
  ng : Row := {}
  /-- Whether the second form has the terms of the first with the other sign (`ng` is then not
  used). -/
  same : Bool := false
  /-- The constant of the form below the value. -/
  c : Int
  /-- The constant of the form below its opposite. -/
  d : Int
  /-- At least `−2^fracBits z_k`: what rounding a coefficient down may cost. -/
  e : Nat
  /-- At least the sum of the sizes of the terms of either form. -/
  abs : Nat := 0
  deriving Inhabited

/-- The sum of the sizes of the terms of a row. -/
def absRow (row : Array (Nat × Int)) : Nat := row.foldl (fun s p => s + p.2.natAbs) 0

/-- What a sweep has gathered. -/
structure Sw where
  /-- For each value, its coefficients in all the forms, one per lane. -/
  T : Array Int
  /-- The constants of the forms. -/
  C : Int
  /-- What rounding may have cost, for any of them. -/
  loss : Nat
  /-- At least the size of every coefficient. -/
  M : Nat
  /-- At least the size of every constant. -/
  Mc : Nat

/-- `A · row` added to the coefficients, `A` with a number per lane. -/
def addTerms (s : Nat) (row : Array (Nat × Int)) (A : Int) (T : Array Int) : Array Int :=
  row.foldl (fun T p => T.modify (s + p.1) (· + p.2 * A)) T

/-- `A · r` added to the coefficients, `A` with a number per lane: `addTerms` for a `Row`. -/
def addRow (s : Nat) (r : Row) (A : Int) (T : Array Int) : Array Int :=
  let B := A.natAbs
  let neg := decide (A < 0)
  r.ws.size.fold (fun i _ T =>
    let w := r.ws.getD i 0
    if w < 2 then T
    else
      let x : Int := (w / 2 * B : Nat)
      T.modify (s + r.ix.getD i 0) fun t => if (w % 2 == 1) == neg then t + x else t - x) T

/-- **One value back**: its coefficients, rounded down, go to the terms of its two forms, the
positive ones to the form below it and the negative ones to the form below its opposite. -/
def stepBack (m : Masks) (q : Cell) (k : Nat) : Sw → Sw
  | ⟨T, C, loss, M, Mc⟩ =>
    let X := T.getD k 0
    if X = 0 then ⟨T, C, loss, M, Mc⟩
    else
      -- its place is not read again: the memory is that of a few nodes, not of the network
      let T := T.setIfInBounds k 0
      let (P, N) := split m X
      let b := capOf (P ||| N) (M >>> m.w + 1) m.caps
      let T := if q.same then addRow q.s q.lo ((P : Int) - (N : Int)) T
        else addRow q.s q.ng N (addRow q.s q.lo P T)
      ⟨T, C + q.c * P + q.d * N, loss + q.e, M + 2 * q.abs * b,
        Mc + (q.c.natAbs + q.d.natAbs) * b⟩

/-- What takes one value back in every lane. -/
inductive Step where
  /-- The same two forms for all lanes. -/
  | cell (q : Cell)
  /-- Forms of its own for each lane: for lane `r` and the coefficient `x`, coefficients of the
  values `idx` and a constant, with `Σ w z + c ≤ x z_k`. -/
  | own (idx : Array Nat) (f : Nat → Int → Array Int × Int)
  deriving Inhabited

/-- The greatest of the numbers `f a`, and 0. -/
def maxOf {α : Type} (f : α → Nat) (l : List α) : Nat := l.foldl (fun m a => max m (f a)) 0

/-- **One value back with forms of its own for each of the `R` lanes.** -/
def stepOwn (m : Masks) (R : Nat) (idx : Array Nat) (f : Nat → Int → Array Int × Int) (k : Nat) :
    Sw → Sw
  | ⟨T, C, loss, M, Mc⟩ =>
    let X := T.getD k 0
    if X = 0 then ⟨T, C, loss, M, Mc⟩
    else
      let T := T.setIfInBounds k 0
      let rs := (lanes m R X).mapIdx f
      ⟨(List.range idx.size).foldl (fun T p =>
          T.modify (idx.getD p 0) (· + join m.K (rs.map fun r => r.1.getD p 0))) T,
        C + join m.K (rs.map (·.2)), loss,
        M + ((List.range idx.size).map fun p => maxOf (fun r => (r.1.getD p 0).natAbs) rs).sum,
        Mc + maxOf (fun r => r.2.natAbs) rs⟩

/-- Back through the values `n − 1, …, 0`; `none` when a lane might be too small. -/
def sweep (m : Masks) (R : Nat) (step : Nat → Step) : Nat → Sw → Option Sw
  | 0, st => some st
  | k + 1, st =>
    if st.M < 2 ^ (m.K - 1) then
      sweep m R step k (match step k with
        | .cell q => stepBack m q k st
        | .own idx f => stepOwn m R idx f k st)
    else none

/-- A linear form in the values, with integer coefficients, and a constant. -/
abbrev Lin := Array (Nat × Int) × Int

/-- The coefficients of the forms, one lane each: `B` is 1 in the lane of the first. -/
def start (K : Nat) : List Lin → Int → Array Int → Array Int
  | [], _, T => T
  | f :: fs, B, T => start K fs (B * 2 ^ K) (addTerms 0 f.1 B T)

/-- **Lower bounds of the forms `fs`** in the values `0, …, n − 1`, in one sweep, form `r` in lane
`r`, of `K` bits; `none` when a lane might be too small. -/
def runWith (K : Nat) (step : Nat → Step) (n : Nat) (fs : List Lin) : Option (List Int) :=
  let R := fs.length
  let m := masks K fracBits sizeBits R
  match sweep m R step n ⟨start K fs 1 (Array.replicate n 0), join K (fs.map (·.2)),
      0, (fs.map fun f => absRow f.1).sum, (fs.map fun f => f.2.natAbs).sum⟩ with
  | none => none
  | some st =>
    if st.Mc < 2 ^ (K - 1) then some ((lanes m R st.C).map (· - (st.loss : Int))) else none

/-- `runWith` for lanes of `laneBits`, or else of `wideBits`. -/
def run (step : Nat → Step) (n : Nat) (fs : List Lin) : Option (List Int) :=
  if fs.all fun f => f.1.all fun p => decide (p.1 < n) then
    match runWith laneBits step n fs with
    | none => runWith wideBits step n fs
    | some vs => some vs
  else none

end Sweep

end NeuralNet

end Englib
