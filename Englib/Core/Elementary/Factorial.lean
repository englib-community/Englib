/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Factorial.Defs
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Factorial without Mathlib: it is Mathlib's

## Main statements

* `Englib.fact_eq`: `fact n = n.factorial`.
-/

@[expose] public section

namespace Englib

/-- **The checker's `fact` is Mathlib's `Nat.factorial`.** -/
theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fact, Nat.factorial, ih]

end Englib
