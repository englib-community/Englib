/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Quantities followed by polynomials with an error: definitions

The definitions of `Englib.Core.Poly.Track` that the checker runs (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Track

/-- Binary places of the coefficients. -/
def places : Nat := 60

/-- The whole number that stands for 1. -/
def one : Int := 2 ^ places

/-- Coefficients kept in a product; the higher ones go to the error. -/
def keep : Nat := 6

/-- The coefficients of a polynomial in `s`, in units of `2⁻⁶⁰`, the constant first. -/
abbrev Coefs := List Int

/-- Sum. -/
def addC : Coefs → Coefs → Coefs
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addC p q

/-- Product, in units of `2⁻¹²⁰`. -/
def mulC : Coefs → Coefs → Coefs
  | [], _ => []
  | a :: p, q => addC (q.map (a * ·)) (0 :: mulC p q)

/-- The sum of the sizes of the coefficients: at or above the size of the polynomial for
`|s| ≤ 1`. -/
def size : Coefs → Int
  | [] => 0
  | a :: p => (a.natAbs : Int) + size p

/-- Back to units of `2⁻⁶⁰`, rounded down. -/
def down (p : Coefs) : Coefs := p.map (· / one)

end Track

/-- A quantity that varies with `s` in `[−1, 1]`: a polynomial in `s` and an error, all in units of
`2⁻⁶⁰`. -/
structure Track where
  /-- The coefficients. -/
  c : Track.Coefs
  /-- The error. -/
  e : Int

namespace Track

/-- Zero. -/
def zero : Track := ⟨[], 0⟩

/-- Is it plainly zero? -/
def isZero (a : Track) : Bool := a.c.isEmpty && a.e == 0

/-- Sum. -/
def add (a b : Track) : Track := ⟨addC a.c b.c, a.e + b.e⟩

/-- Product with a whole number, without rounding. -/
def times (k : Int) (a : Track) : Track := ⟨a.c.map (k * ·), k.natAbs * a.e⟩

/-- Difference. -/
def sub (a b : Track) : Track := a.add (b.times (-1))

/-- Product with the number `y / 2⁶⁰`. -/
def scale (y : Int) (a : Track) : Track :=
  if y == 0 || a.isZero then zero
  else ⟨down (a.c.map (y * ·)), y.natAbs * a.e / one + 1 + a.c.length⟩

/-- Product. -/
def mul (a b : Track) : Track :=
  if a.isZero || b.isZero then zero else
  let p := mulC a.c b.c
  let lo := p.take keep
  ⟨down lo, (size a.c * b.e + a.e * size b.c + a.e * b.e + size (p.drop keep)) / one + 1 +
    lo.length⟩

/-- A number. -/
def ofRat (q : Rat) : Track := if q = 0 then zero else ⟨[(q * one).floor], 1⟩

/-- A polynomial in `h s` with fractions as coefficients, and an error. -/
def ofPoly (h : Rat) (p : List Rat) (err : Rat) : Track :=
  ⟨go 1 p, p.length + (-(-(err * one)).floor)⟩
where
  /-- The coefficients of the powers of `h s`, from the power `r = hᵏ` on. -/
  go (r : Rat) : List Rat → Coefs
    | [] => []
    | a :: p => (a * r * one).floor :: go (r * h) p

/-- At or above the size of the quantity, in units of `2⁻⁶⁰`. -/
def bound (a : Track) : Int := size a.c + a.e

/-- The quantity is at most `L` for `|s| ≤ 1`: a cubic is at most the largest of its four control
values (Bézier); the higher terms are bounded by their sizes. -/
def below (t : Track) (L : Rat) : Bool :=
  let a := t.c.getD 0 0
  let b := t.c.getD 1 0
  let c := t.c.getD 2 0
  let d := t.c.getD 3 0
  let r := (3 * L * one).floor - 3 * (size (t.c.drop 4) + t.e)
  decide (3 * (a - b + c - d) ≤ r) && decide (3 * a - b - c + 3 * d ≤ r) &&
    decide (3 * a + b - c - 3 * d ≤ r) && decide (3 * (a + b + c + d) ≤ r)

/-- The quantity is at least `L` for `|s| ≤ 1`. -/
def above (t : Track) (L : Rat) : Bool := (t.times (-1)).below (-L)

/-- A sum of quantities. -/
def sum {n : Nat} (f : Fin n → Track) : Track :=
  (List.finRange n).foldr (fun j acc => (f j).add acc) zero

/-! ### Linear equations with coefficients that vary -/

/-- What the search gives for `m` linear equations, not trusted: an approximate inverse `Y` (in
units of `2⁻⁶⁰`), an approximate solution, and positive sizes in which the errors are measured. -/
structure Guess (m : Nat) where
  /-- The approximate inverse. -/
  Y : Vector (Vector Int m) m
  /-- The approximate solution. -/
  u : Vector Coefs m
  /-- The sizes. -/
  w : Vector Int m

/-- The largest of `f 0, …, f (n − 1)`, and 0. -/
def maxOver {n : Nat} (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldr (fun i a => max (f i) a) 0

/-- Sum of whole numbers. -/
def sumZ {n : Nat} (f : Fin n → Int) : Int := ((List.finRange n).map f).sum

variable {m : Nat}

/-- The factor by which one correction shrinks an error: row by row, `|I − Y A| w ≤ q w`. -/
def Guess.factor (g : Guess m) (A : Fin m → Fin m → Track) : Rat :=
  maxOver fun i : Fin m => ((sumZ fun j : Fin m =>
    (Track.sub (if i = j then ⟨[one], 0⟩ else zero)
      (sum fun k : Fin m => (A k j).scale g.Y[i][k])).bound * g.w[j] : Int) : Rat) /
        ((one * g.w[i] : Int) : Rat)

/-- The size of the correction of the approximate solution. -/
def Guess.start (g : Guess m) (A : Fin m → Fin m → Track) (b : Fin m → Track) : Rat :=
  let r : Vector Track m := Vector.ofFn fun k : Fin m =>
    (b k).sub (sum fun j : Fin m => (A k j).mul ⟨g.u[j], 0⟩)
  maxOver fun i : Fin m =>
    (((sum fun k : Fin m => r[k].scale g.Y[i][k]).bound : Int) : Rat) / (g.w[i] : Rat)

/-- The solution of `A u = b`, followed by polynomials with an error (`none` when the guess is not
good enough). -/
def Guess.solve (g : Guess m) (A : Fin m → Fin m → Track) (b : Fin m → Track) :
    Option (Vector Track m) :=
  let q := g.factor A
  if (List.finRange m).all (fun i : Fin m => decide (0 < g.w[i])) && decide (q < 1) then
    let ρ := g.start A b / (1 - q)
    some (Vector.ofFn fun i : Fin m => ⟨g.u[i], -(-(ρ * g.w[i])).floor⟩)
  else none

end Track

end Englib
