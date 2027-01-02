/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Motion.Defs

/-!
# Mass and inertia of a link: what the checker runs

The theorems are in `Englib.Control.Robotics.Inertia`.

## Main definitions

* `Sym3`: a symmetric 3 by 3 matrix; `Sym3.spread`: the second moments of the mass, from the inertia.
* `Sym3.psd`: the exact test that no direction has a negative second moment.
* `inBox`: the test that the mass can lie within a box.

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

namespace Englib.Robot

/-- A symmetric 3 by 3 matrix. -/
structure Sym3 where
  /-- First row, first column. -/
  xx : Rat
  /-- First row, second column. -/
  xy : Rat
  /-- First row, third column. -/
  xz : Rat
  /-- Second row, second column. -/
  yy : Rat
  /-- Second row, third column. -/
  yz : Rat
  /-- Third row, third column. -/
  zz : Rat
  deriving DecidableEq, Repr

/-- The second moments of the mass about its centre (`∑ m x x`, `∑ m x y`, …), from the inertia
matrix about the centre: half its trace on the diagonal, minus the matrix. The entries off the
diagonal of an inertia matrix are `-∑ m x y`, as in a robot description (URDF). -/
def Sym3.spread (I : Sym3) : Sym3 :=
  ⟨(I.yy + I.zz - I.xx) / 2, -I.xy, -I.xz, (I.xx + I.zz - I.yy) / 2, -I.yz,
    (I.xx + I.yy - I.zz) / 2⟩

/-- Whether the matrix `[[a, b], [b, c]]` is positive semidefinite. -/
def psd2 (a b c : Rat) : Bool := decide (0 ≤ a) && decide (0 ≤ c) && decide (b * b ≤ a * c)

/-- Whether a matrix is positive semidefinite: eliminate the first variable, or, if its square does
not appear, ask that it does not appear at all. -/
def Sym3.psd (S : Sym3) : Bool :=
  if S.xx = 0 then decide (S.xy = 0) && decide (S.xz = 0) && psd2 S.yy S.yz S.zz
  else decide (0 < S.xx) && psd2 (S.yy - S.xy * S.xy / S.xx) (S.yz - S.xy * S.xz / S.xx)
    (S.zz - S.xz * S.xz / S.xx)

/-- Along one axis: whether a mass `m` with its centre at `c` and second moment `s` about it can lie
between `low` and `high`. -/
def inRange (m c s low high : Rat) : Bool :=
  decide (low ≤ c) && decide (c ≤ high) && decide (s ≤ m * ((c - low) * (high - c)))

/-- Whether the mass can lie within a box, axis by axis. -/
def inBox (m : Rat) (c : V3 Rat) (S : Sym3) (low high : V3 Rat) : Bool :=
  inRange m c.x S.xx low.x high.x && inRange m c.y S.yy low.y high.y &&
    inRange m c.z S.zz low.z high.z

end Englib.Robot
