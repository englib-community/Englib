/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.McDc.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# Modified condition/decision coverage (MC/DC)

A decision such as `A and (B or C)` has conditions `A`, `B` and `C`. A set of test vectors
reaches *modified condition/decision coverage* if each condition has been shown to affect the
outcome on its own. In the *unique-cause* form, which is the one checked here, that means two tests
that differ in that condition and in no other, and whose outcomes differ.

## Main definitions

* `McDc.Expr n`: a decision over `n` conditions, with `McDc.Expr.eval`.
* `McDc.Suite n`: the decision, its test vectors and a pair of tests for each condition.
* `McDc.Suite.Check`: every pair is an independence pair; `McDc.Suite.check` is the same as a
  `Bool` (`check_iff`).

## Main statements

* `McDc.Suite.effect`: the outcome of the decision differs between the two tests of a condition
  while only that condition changed.
* `McDc.Suite.both_values`: every condition takes both values in the tests.
* `McDc.Suite.both_outcomes`: the decision takes both outcomes in the tests, if it has a
  condition.

## Implementation notes

Only unique-cause is checked. A condition that appears twice in a decision is one condition
here: its occurrences change together (the standard also looks at each occurrence, and a coupled
pair has no unique-cause pair). The masking and short-circuit forms are not covered. Coverage
of statements, and of entry and exit points, is a separate objective and is not checked.

## Tags

MC/DC, structural coverage, DO-178C, ISO 26262, test, decision

## Summary

- Contents: modified condition/decision coverage of a decision
- Results: **every condition independently affects the outcome in two of the tests**

## Field

ANZSRC 2020 `401003`
-/

@[expose] public section

namespace Englib.McDc

namespace Suite

variable {n : ℕ} {t : Suite n}

theorem check_iff : t.check = true ↔ t.Check := by
  simp [check, Check]

instance : Decidable t.Check := decidable_of_iff _ t.check_iff

/-- **Only that condition changed, and the outcome changed with it.** -/
theorem effect (h : t.Check) (c : Fin n) :
    (∀ d, d ≠ c → t.test (t.pair c).1 d = t.test (t.pair c).2 d) ∧
    t.test (t.pair c).1 c ≠ t.test (t.pair c).2 c ∧
    t.decision.eval (t.test (t.pair c).1) ≠ t.decision.eval (t.test (t.pair c).2) :=
  (h c).2.2

/-- **The tests of a pair exist.** -/
theorem pair_lt (h : t.Check) (c : Fin n) :
    (t.pair c).1 < t.count ∧ (t.pair c).2 < t.count := ⟨(h c).1, (h c).2.1⟩

/-- **Every condition takes both values in the tests.** -/
theorem both_values (h : t.Check) (c : Fin n) :
    (∃ k, t.test k c = true) ∧ ∃ k, t.test k c = false := by
  have hne := (effect h c).2.1
  cases h1 : t.test (t.pair c).1 c
  · cases h2 : t.test (t.pair c).2 c
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨⟨_, h2⟩, ⟨_, h1⟩⟩
  · exact ⟨⟨_, h1⟩, ⟨_, by simpa [h1] using hne.symm⟩⟩

/-- **The decision takes both outcomes in the tests.** -/
theorem both_outcomes (h : t.Check) (c : Fin n) :
    (∃ k, t.decision.eval (t.test k) = true) ∧ ∃ k, t.decision.eval (t.test k) = false := by
  have hne := (effect h c).2.2
  cases h1 : t.decision.eval (t.test (t.pair c).1)
  · cases h2 : t.decision.eval (t.test (t.pair c).2)
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨⟨_, h2⟩, ⟨_, h1⟩⟩
  · exact ⟨⟨_, h1⟩, ⟨_, by simpa [h1] using hne.symm⟩⟩

end Suite

end Englib.McDc
