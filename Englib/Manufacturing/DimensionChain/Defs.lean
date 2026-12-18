/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Dimension chains: every feature placed once, and tolerance stack-up: definitions

The definitions of `Englib.Manufacturing.DimensionChain` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401402`
-/

@[expose] public section
universe u

namespace Englib

namespace DimChain

/-- A dimension between features `a` and `b` along one direction: the position of `b` minus the
position of `a` is `nom` (in one length unit, mm for example), and may differ from it by `lo` to
`hi` (the deviations: `lo ≤ hi`, for example `-1/10` and `1/10`). -/
structure Dim where
  /-- The feature it is measured from. -/
  a : Nat
  /-- The feature it is measured to. -/
  b : Nat
  /-- The nominal value. -/
  nom : Rat
  /-- The lower deviation (added to `nom`). -/
  lo : Rat
  /-- The upper deviation (added to `nom`). -/
  hi : Rat

/-- A chain of dimensions along one direction: `n` features, feature 0 is the datum, and
`dim i` (for `i < n − 1`) places feature `i + 1`. -/
structure Chain where
  /-- The number of features. -/
  n : Nat
  /-- The dimensions. -/
  dim : Nat → Dim

namespace Chain

variable (C : Chain)

/-- **The shape check**: dimension `i` joins feature `i + 1` to a feature before it (either way
round), and its deviations are in order, `lo ≤ hi`. -/
def treeOk : Bool := (List.range (C.n - 1)).all fun i =>
  (((C.dim i).b == i + 1 && decide ((C.dim i).a < i + 1)) ||
    ((C.dim i).a == i + 1 && decide ((C.dim i).b < i + 1))) && decide ((C.dim i).lo ≤ (C.dim i).hi)

/-- How the position of feature `k` depends on the value of dimension `j`: `+1`, `−1` or `0`
(the signed path from the datum). -/
def coef : Nat → Nat → Int
  | 0, _ => 0
  | i + 1, j =>
    if (C.dim i).b = i + 1 then
      (if (C.dim i).a < i + 1 then coef (C.dim i).a j else 0) + (if j = i then 1 else 0)
    else
      (if (C.dim i).b < i + 1 then coef (C.dim i).b j else 0) - (if j = i then 1 else 0)
termination_by k => k
decreasing_by all_goals omega

variable {C}

/-- The smallest value of `c · x` for `x` in `[l, h]` (with `l ≤ h`). -/
def lowTerm (c : Int) (l h : Rat) : Rat := if 0 ≤ c then c * l else c * h

/-- The largest value of `c · x` for `x` in `[l, h]`. -/
def highTerm (c : Int) (l h : Rat) : Rat := if 0 ≤ c then c * h else c * l

variable (C)

variable {C}

variable (C)

/-- The position of feature `k` from the values `v` of the dimensions. Over `Rat`, the model's
`pos` (`posQ_eq`); written by hand. -/
def posQ (v : Nat → Rat) (k : Nat) : Rat :=
  (List.ofFn fun (j : Fin (C.n - 1)) => (C.coef k j : Rat) * v j).sum

/-- The smallest distance from feature `a` to feature `b`. The model's `lowGap` (`lowGapQ_eq`);
written by hand. -/
def lowGapQ (a b : Nat) : Rat := (List.ofFn fun (j : Fin (C.n - 1)) =>
  lowTerm (C.coef b j - C.coef a j) ((C.dim j).nom + (C.dim j).lo)
    ((C.dim j).nom + (C.dim j).hi)).sum

/-- The largest distance from feature `a` to feature `b`. The model's `highGap`
(`highGapQ_eq`); written by hand. -/
def highGapQ (a b : Nat) : Rat := (List.ofFn fun (j : Fin (C.n - 1)) =>
  highTerm (C.coef b j - C.coef a j) ((C.dim j).nom + (C.dim j).lo)
    ((C.dim j).nom + (C.dim j).hi)).sum

variable {C}

end Chain

end DimChain

end Englib

