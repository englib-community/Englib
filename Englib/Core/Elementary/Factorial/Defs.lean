/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Factorial without Mathlib

`n!` as core Lean computes it, for checkers that run without Mathlib. `Englib.fact_eq` (in
`Englib.Core.Elementary.Factorial`) proves it is Mathlib's `Nat.factorial`.
-/

@[expose] public section

namespace Englib

/-- `n!`: `0! = 1`, `(n + 1)! = (n + 1) n!` (Mathlib's `Nat.factorial`: `fact_eq`). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

end Englib
