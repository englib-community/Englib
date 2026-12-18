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

/-- `l` strictly increases, as core Lean computes it (Mathlib's `List.IsChain (· < ·)`:
`ascending_iff`). -/
def ascending : List Nat → Bool
  | a :: b :: l => decide (a < b) && ascending (b :: l)
  | _ => true

/-- **What the checker computes to tell faults apart.** `sig f` lists the tests that see fault
`f`, in increasing order. `ptr k j` says where test `k` is in the list of the `j`-th fault it
sees; `back f i` says where fault `f` is in the `i`-th test of its list. `ord` puts the faults in
an order where `code (sig ·)` strictly grows, and `pos` gives each fault's place in it. -/
def ApartCheck (sig : Fin n → Array Nat) (ptr : Nat → Nat → Nat) (back : Fin n → Nat → Nat)
    (ord pos : Fin n → Fin n) : Prop :=
  (∀ k ∈ List.range t.tests.size, ∀ j ∈ List.range (t.tests.getD k #[]).size,
    ∀ g ∈ (t.tests.getD k #[])[j]?, (sig g)[ptr k j]? = some k) ∧
  (∀ f, ∀ i ∈ List.range (sig f).size,
    ∀ k ∈ (sig f)[i]?, (t.tests[k]?.bind (·[back f i]?)) = some f) ∧
  (∀ f, ascending (sig f).toList = true) ∧
  (∀ f, ord (pos f) = f) ∧
  (∀ i : Fin n, ∀ h : i.val + 1 < n,
    code (sig (ord i)).toList < code (sig (ord ⟨i.val + 1, h⟩)).toList)

/-- The same check as plain loops, fast on large tables. -/
def apartB (sig : Fin n → Array Nat) (ptr : Nat → Nat → Nat) (back : Fin n → Nat → Nat)
    (ord pos : Fin n → Fin n) : Bool :=
  ((List.range t.tests.size).all fun k => (List.range (t.tests.getD k #[]).size).all fun j =>
    ((t.tests.getD k #[])[j]?).all fun g => (sig g)[ptr k j]? == some k) &&
  (List.finRange n).all fun f =>
    ((List.range (sig f).size).all fun i => ((sig f)[i]?).all fun k =>
      (t.tests[k]?.bind (·[back f i]?)) == some f) &&
    ascending (sig f).toList && ord (pos f) == f &&
    decide (∀ h : f.val + 1 < n,
      code (sig (ord f)).toList < code (sig (ord ⟨f.val + 1, h⟩)).toList)

end Table

end Englib.Testability

