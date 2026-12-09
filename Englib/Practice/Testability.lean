/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Fintype.Basic

/-!
# Testability: is every fault seen by some test?

A system has faults it should be able to find (a sensor stuck, a wire cut, a memory error), and
tests or checks that run on it (a self-test at start, a health monitor, a test bench). Each
test sees some of the faults. A fault no test sees can stay hidden until it does harm.

## Main definitions

* `Testability.Table n`: `n` faults, the faults each test sees, and for each fault a *witness*:
  which test sees it, and where in that test's list.
* `Testability.Table.Check`: every witness points to its fault.

## Main statements

* `Testability.Table.seen`: **every fault is seen by some test.**

## Implementation notes

The witnesses make the check one look-up per fault. The table says what each test is
*designed* to see; whether it really does is shown by the tests themselves (for example by
injecting each fault).

## Tags

testability, fault coverage, built-in test, diagnostics
-/

namespace Englib.Testability

/-- A table of `n` faults and the tests that see them. -/
structure Table (n : ℕ) where
  /-- The faults each test sees. -/
  tests : Array (Array (Fin n))
  /-- For each fault: the test that sees it, and its place in that test's list. -/
  witness : Fin n → ℕ × ℕ

namespace Table

variable {n : ℕ} (t : Table n)

/-- **The exact check**: each fault's witness points to it. -/
def Check : Prop := ∀ f, (t.tests[(t.witness f).1]?.bind (·[(t.witness f).2]?)) = some f

instance : Decidable t.Check := by unfold Check; infer_instance

variable {t}

/-- **Every fault is seen by some test.** -/
theorem seen (h : t.Check) (f : Fin n) :
    ∃ (k : ℕ) (s : Array (Fin n)), t.tests[k]? = some s ∧ f ∈ s := by
  have hf := h f
  cases hk : t.tests[(t.witness f).1]? with
  | none => simp [hk] at hf
  | some s =>
    rw [hk, Option.bind_some] at hf
    exact ⟨_, s, hk, Array.mem_of_getElem? hf⟩

end Table

end Englib.Testability
