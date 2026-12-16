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
