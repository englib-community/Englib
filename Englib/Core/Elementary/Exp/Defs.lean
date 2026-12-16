/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Exact bounds for the exponential and the logarithm: definitions

The definitions of `Englib.Core.Elementary.Exp` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ExpBounds

/-- Number of Taylor terms. -/
def terms : Nat := 20

/-- Rounding grid: `10¹⁵`. -/
def grid : Rat := 10 ^ 15

/-- `x` rounded down to the grid. -/
def roundDown (x : Rat) : Rat := (x * grid).floor / grid

/-- `x` rounded up to the grid. -/
def roundUp (x : Rat) : Rat := (-(-(x * grid)).floor) / grid

/-- `n!`, computed as core Lean can (Mathlib's `Nat.factorial`: `fact_eq`). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Taylor sum `∑_{i < n} rⁱ / i!`. Over `Rat`, the model's `taylor` (`taylorQ_eq`). -/
def taylorQ (r : Rat) : Rat :=
  (List.ofFn fun (j : Fin terms) => (fun i : Nat => r ^ i / (fact i : Rat)) j).sum

/-- Remainder bound `|r|ⁿ (n + 1) / (n! n)`. Over `Rat`, the model's `remainder`
(`remainderQ_eq`). -/
def remainderQ (r : Rat) : Rat :=
  r.abs ^ terms * ((terms.succ : Rat) / ((fact terms : Rat) * terms))

/-- Number of pieces: `exp q = (exp (q / m))ᵐ` with `|q / m| ≤ 1`.
Over `Rat`, the model's `pieces` (`piecesQ_eq`). -/
def piecesQ (q : Rat) : Nat := (-(-((q).abs)).floor).toNat + 1

/-- A fraction below `exp q` (direct). Over `Rat`, the model's `expLoP` (`expLoPQ_eq`). -/
def expLoPQ (q : Rat) : Rat :=
  let r := q / piecesQ q
  roundDown (roundDown (max 0 (taylorQ r - remainderQ r)) ^ piecesQ q)

/-- A fraction above `exp q` (direct). Over `Rat`, the model's `expHiP` (`expHiPQ_eq`). -/
def expHiPQ (q : Rat) : Rat :=
  let r := q / piecesQ q
  roundUp (roundUp (taylorQ r + remainderQ r) ^ piecesQ q)

/-- A fraction below `exp q`. Over `Rat`, the model's `expLo` (`expLoQ_eq`). -/
def expLoQ (q : Rat) : Rat := if q < 0 ∧ 0 < expHiPQ (-q) then 1 / expHiPQ (-q) else expLoPQ q

/-- A fraction above `exp q`. Over `Rat`, the model's `expHi` (`expHiQ_eq`). -/
def expHiQ (q : Rat) : Rat := if q < 0 ∧ 0 < expLoPQ (-q) then 1 / expLoPQ (-q) else expHiPQ q

end ExpBounds

end Englib
