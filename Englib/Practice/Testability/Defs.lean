/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Testability: is every fault seen by some test?: definitions

The definitions of `Englib.Practice.Testability` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Testability

/-- A table of `n` faults and the tests that see them. -/
structure Table (n : Nat) where
  /-- The faults each test sees. -/
  tests : Array (Array (Fin n))
  /-- For each fault: the test that sees it, and its place in that test's list. -/
  witness : Fin n → Nat × Nat

namespace Table

variable {n : Nat} (t : Table n)

/-- **The exact check**: each fault's witness points to it. -/
def Check : Prop := ∀ f, (t.tests[(t.witness f).1]?.bind (·[(t.witness f).2]?)) = some f

/-- The check, decided by a plain loop (fast on long lists). -/
instance : Decidable t.Check :=
  decidable_of_iff ((List.finRange n).all fun f =>
      (t.tests[(t.witness f).1]?.bind (·[(t.witness f).2]?)) == some f)
    (by simp only [Check, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies])

variable {t}

/-- Test `k` sees fault `f`. -/
def Sees (k : Nat) (f : Fin n) : Prop := ∃ s, t.tests[k]? = some s ∧ f ∈ s

/-- The number read from a list of tests: `2ᵏ` for each test `k`. -/
def code (l : List Nat) : Nat := (l.map (2 ^ ·)).sum

end Table

end Englib.Testability

