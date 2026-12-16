/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Linear.SparseCheck

/-!
# Error bounds for large sparse symmetric models: definitions

The definitions of `Englib.Core.Linear.SparseSolve` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace SparseSolve

section Sums

variable {β : Type} (l : List β)

end Sums

/-- The sum of `c · g k` over a list of pairs `(k, c)` with whole `c`. -/
def ksum {α : Type} (g : α → Rat) (l : List (α × Int)) : Rat :=
  (l.map fun t => (t.2 : Rat) * g t.1).sum

variable {α : Type}

/-- The value of `xᵢ xⱼ` at the position `(i, j)`. -/
def pairVal (x : Nat → Rat) (k : Nat × Nat) : Rat := x k.1 * x k.2

/-- The value of `xₖ²` at the index `k`. -/
def sqVal (x : Nat → Rat) (k : Nat) : Rat := x k * x k

/-- The quadratic form `Σᵢ xᵢ (K_num x)ᵢ` of the whole-number rows. -/
def quad (K : Array Row) (x : Nat → Rat) : Rat :=
  ((List.range K.size).map fun i => x i * dotQ x (K.getD i [])).sum

/-- The squared length `Σᵢ xᵢ²` over the first `n` entries. -/
def sqn (n : Nat) (x : Nat → Rat) : Rat := ((List.range n).map fun i => x i * x i).sum

/-- `u` solves the model `(K_num / dK) u = f`: every row gives its right-hand side. -/
def Solves (K : Array Row) (dK : Nat) (f u : Nat → Rat) : Prop :=
  ∀ i < K.size, dotQ u (K.getD i []) / dK = f i

/-- A vector on `Fin n`, extended by 0. -/
def ext {n : Nat} (y : Fin n → Rat) (j : Nat) : Rat := if h : j < n then y ⟨j, h⟩ else 0

end SparseSolve

end Englib
