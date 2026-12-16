/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Tables of two inputs read on smooth curves: definitions

The definitions of `Englib.Core.Table.CurveTwoInputs` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace Curve2

/-- The lowest value of `c σ` for `σ` from `lo` to `hi`. -/
def tLo (c lo hi : Rat) : Rat := min (c * lo) (c * hi)

/-- The highest value of `c σ` for `σ` from `lo` to `hi`. -/
def tHi (c lo hi : Rat) : Rat := max (c * lo) (c * hi)

/-- The weight of control value `j` in the blossom at `(a, b, c)`. -/
def wt (a b c : Rat) (j : Nat) : Rat :=
  match j with
  | 0 => (1 - a) * (1 - b) * (1 - c)
  | 1 => a * (1 - b) * (1 - c) + (1 - a) * b * (1 - c) + (1 - a) * (1 - b) * c
  | 2 => a * b * (1 - c) + a * (1 - b) * c + (1 - a) * b * c
  | _ => a * b * c

/-- The weight of control value `j` in control value `i` of the part from `sa` to `sb`. -/
def pw (sa sb : Rat) (i j : Nat) : Rat :=
  match i with
  | 0 => wt sa sa sa j
  | 1 => wt sa sa sb j
  | 2 => wt sa sb sb j
  | _ => wt sb sb sb j

/-- First blossom argument of part control value `i` of the part from `sa` to `sb`: the
arguments are `(sa, sa, sa)`, `(sa, sa, sb)`, `(sa, sb, sb)` and `(sb, sb, sb)`. -/
def arg1 (sa sb : Rat) (i : Nat) : Rat := if i < 3 then sa else sb

/-- Second blossom argument of part control value `i`. -/
def arg2 (sa sb : Rat) (i : Nat) : Rat := if i < 2 then sa else sb

/-- Third blossom argument of part control value `i`. -/
def arg3 (sa sb : Rat) (i : Nat) : Rat := if i < 1 then sa else sb

/-- A lower bound of `∑ⱼ wⱼ cⱼ` when each `cⱼ` is between `L j` and `H j`. -/
def comboLo (w L H : Nat → Rat) : Rat :=
  tLo (w 0) (L 0) (H 0) + tLo (w 1) (L 1) (H 1) + tLo (w 2) (L 2) (H 2) + tLo (w 3) (L 3) (H 3)

/-- An upper bound of `∑ⱼ wⱼ cⱼ` when each `cⱼ` is between `L j` and `H j`. -/
def comboHi (w L H : Nat → Rat) : Rat :=
  tHi (w 0) (L 0) (H 0) + tHi (w 1) (L 1) (H 1) + tHi (w 2) (L 2) (H 2) + tHi (w 3) (L 3) (H 3)

/-- Lowest of the ranges of the four part control values. -/
def hullLo (L H : Nat → Rat) (sa sb : Rat) : Rat :=
  min (min (comboLo (pw sa sb 0) L H) (comboLo (pw sa sb 1) L H))
    (min (comboLo (pw sa sb 2) L H) (comboLo (pw sa sb 3) L H))

/-- Highest of the ranges of the four part control values. -/
def hullHi (L H : Nat → Rat) (sa sb : Rat) : Rat :=
  max (max (comboHi (pw sa sb 0) L H) (comboHi (pw sa sb 1) L H))
    (max (comboHi (pw sa sb 2) L H) (comboHi (pw sa sb 3) L H))

/-- A lower bound of the change between part control values `i` and `i + 1`. -/
def stepLo (L H : Nat → Rat) (sa sb : Rat) (i : Nat) : Rat :=
  comboLo (fun j => pw sa sb (i + 1) j - pw sa sb i j) L H

/-- An upper bound of the change between part control values `i` and `i + 1`. -/
def stepHi (L H : Nat → Rat) (sa sb : Rat) (i : Nat) : Rat :=
  comboHi (fun j => pw sa sb (i + 1) j - pw sa sb i j) L H

/-- **Along `y` on the part from `sa` to `sb` of a piece of height `h`**: the lowest slope per
unit of `y`, from the changes between part control values; `ya`, `yb` are the ends of the part
in `y` (0 when they are equal). -/
def pyLo (L H : Nat → Rat) (sa sb ya yb : Rat) : Rat :=
  if ya = yb then 0 else
    3 * min (stepLo L H sa sb 0) (min (stepLo L H sa sb 1) (stepLo L H sa sb 2)) / (yb - ya)

/-- The highest slope per unit of `y` on the part (see `pyLo`). -/
def pyHi (L H : Nat → Rat) (sa sb ya yb : Rat) : Rat :=
  if ya = yb then 0 else
    3 * max (stepHi L H sa sb 0) (max (stepHi L H sa sb 1) (stepHi L H sa sb 2)) / (yb - ya)

end Curve2

end Englib
