/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: matrices over `Rat` without Mathlib

`Englib.Core.MatQ`: products, blocks and `LDLᵀ` certificates computed by the checker, on small
matrices whose results are known.
-/

namespace Englib.Tests

open Englib.MatQ

/-- The matrix with the given rows (`0` outside them). -/
def rows {m n : Nat} (r : List (List Rat)) : Fin m → Fin n → Rat :=
  fun i j => (r.getD i []).getD j 0

/-- `[[1, 2], [3, 4]]`. -/
def mA : Fin 2 → Fin 2 → Rat := rows [[1, 2], [3, 4]]

/-- `[[0, 1], [1, 0]]`. -/
def mS : Fin 2 → Fin 2 → Rat := fun i j => if i = j then 0 else 1

-- `A S` swaps the columns of `A`: `[[2, 1], [4, 3]]`.
#guard (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
  mul mA mS i j == rows (m := 2) (n := 2) [[2, 1], [4, 3]] i j

-- `Aᵀ` and `A x`, `x = (1, 1)`: `(3, 7)`.
#guard transpose mA 0 1 == 3 && mulVec mA (fun _ => 1) 1 == 7

-- `xᵀ A x = 10` for `x = (1, 1)`.
#guard quad mA (fun _ => 1) == 10

-- A stored matrix has the same entries.
#guard decide (Same (memo mA) mA)

-- `[[4, 2], [2, 2]] = L diag(4, 1) Lᵀ` with `L = [[1, 0], [1/2, 1]]`: positive semidefinite.
#guard decide (MatQ.PSDCert (rows (m := 2) (n := 2) [[4, 2], [2, 2]])
  (rows [[1, 0], [1 / 2, 1]]) fun i => [4, 1].getD i 0)

-- The same factor with a negative diagonal entry is refused.
#guard !decide (MatQ.PSDCert (rows (m := 2) (n := 2) [[4, 2], [2, 0]])
  (rows [[1, 0], [1 / 2, 1]]) fun i => [4, -1].getD i 0)

-- Blocks over `Fin 1 ⊕ Fin 2`: the corner of `[[1, A₁], [A₂, A]]` is read from `A`.
#guard fromBlocks (fun (_ : Fin 1) (_ : Fin 1) => (1 : Rat)) (fun _ j => mA 0 j)
  (fun i _ => mA i 0) mA (.inr 1) (.inr 0) == 3

-- Sums run over every element of `Fin 2 ⊕ Fin 3` once.
#guard MatQ.sum (fun (_ : Fin 2 ⊕ Fin 3) => (1 : Rat)) == 5

end Englib.Tests
