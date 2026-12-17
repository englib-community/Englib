/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ODE.Path.Defs

/-!
# Trajectories in new coordinates, checked with slope tables: definitions

The definitions of `Englib.Core.ODE.Matrix` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ODEMatrix

variable {n : Nat}

/-- A table stored as an array of rows, so that each entry is computed once. -/
def tabA {α : Type} (f : Fin n → Fin n → α) : Array (Array α) :=
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => f i j

/-- Entry `(i, j)` of a stored table (`d` outside it). -/
def look {α : Type} (d : α) (A : Array (Array α)) (i j : Fin n) : α := (A.getD i #[]).getD j d

end ODEMatrix

end Englib

namespace Englib

namespace ODEMatrix

variable {n : Nat}

/-- How much values `i` and `j` push each other apart, from ranges `lo`, `hi` of a matrix: the
largest size of `A i j + A j i` (`0` for `j = i`). Over `Rat`, the model's `push` (`pushQ_eq`). -/
def pushQ (lo hi : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  if j = i then 0 else max (lo i j + lo j i).abs (hi i j + hi j i).abs

/-- How fast value `i` can move away: the high end of `A i i` plus half the pushes.
Over `Rat`, the model's `rateOf` (`rateOfQ_eq`). -/
def rateOfQ (lo hi : Fin n → Fin n → Rat) (i : Fin n) : Rat :=
  hi i i + ((List.ofFn fun j => pushQ lo hi i j).sum) / 2

/-- Entry `i` of the defect in the new coordinates is at most `∑ₖ |Q i k| εₖ`, when the defect
of equation `k` is at most `εₖ`. Over `Rat`, the model's `defIn` (`defInQ_eq`). -/
def defInQ (Q : Fin n → Fin n → Rat) (εv : Fin n → Rat) (i : Fin n) : Rat :=
  (List.ofFn fun k => (Q i k).abs * εv k).sum

/-- The matrix that turns old coordinates into new ones: `C = Q' P`.
Over `Rat`, the model's `change` (`changeQ_eq`). -/
def changeQ (P Q' : Fin n → Fin n → Rat) (r j : Fin n) : Rat :=
  (List.ofFn fun k => Q' r k * P k j).sum

/-- `Cᵀ C`: how `C` stretches lengths (`|C w|² = wᵀ (Cᵀ C) w`).
Over `Rat`, the model's `gram` (`gramQ_eq`). -/
def gramQ (C : Fin n → Fin n → Rat) (i j : Fin n) : Rat := (List.ofFn fun r => C r i * C r j).sum

end ODEMatrix

end Englib
