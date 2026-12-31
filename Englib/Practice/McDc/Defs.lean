/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Modified condition/decision coverage: definitions

The definitions of `Englib.Practice.McDc` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401003`
-/

@[expose] public section

namespace Englib.McDc

/-- A Boolean decision over `n` conditions. -/
inductive Expr (n : Nat) where
  /-- The condition with this index. -/
  | var (i : Fin n)
  /-- A constant. -/
  | const (b : Bool)
  /-- Negation. -/
  | not (e : Expr n)
  /-- Conjunction. -/
  | and (a b : Expr n)
  /-- Disjunction. -/
  | or (a b : Expr n)
  /-- Exclusive or. -/
  | xor (a b : Expr n)

namespace Expr

variable {n : Nat}

/-- The outcome of a decision for the values `a` of the conditions. -/
def eval (a : Fin n → Bool) : Expr n → Bool
  | var i => a i
  | const b => b
  | not e => !e.eval a
  | and x y => x.eval a && y.eval a
  | or x y => x.eval a || y.eval a
  | xor x y => x.eval a != y.eval a

end Expr

/-- A decision, `count` test vectors (the value of each of the `n` conditions in each test, the
tests being numbered from 0) and, for each condition, the two tests that show it independently
affects the outcome. -/
structure Suite (n : Nat) where
  /-- The number of tests. -/
  count : Nat
  /-- The decision. -/
  decision : Expr n
  /-- The values of the conditions in each test. -/
  test : Nat → Fin n → Bool
  /-- For each condition, the two tests of its independence pair. -/
  pair : Fin n → Nat × Nat

namespace Suite

variable {n : Nat} (t : Suite n)

/-- The pair of a condition differs in that condition and no other, and its outcomes differ
(**unique-cause** modified condition/decision coverage). -/
def Independent (c : Fin n) : Prop :=
  (t.pair c).1 < t.count ∧ (t.pair c).2 < t.count ∧
  (∀ d, d ≠ c → t.test (t.pair c).1 d = t.test (t.pair c).2 d) ∧
  t.test (t.pair c).1 c ≠ t.test (t.pair c).2 c ∧
  t.decision.eval (t.test (t.pair c).1) ≠ t.decision.eval (t.test (t.pair c).2)

instance (c : Fin n) : Decidable (t.Independent c) := by unfold Independent; infer_instance

/-- **Exact check.** Every condition has an independence pair. -/
def Check : Prop := ∀ c, t.Independent c

/-- **The check**, one condition at a time. -/
def check : Bool := (List.finRange n).all fun c => decide (t.Independent c)

end Suite

end Englib.McDc
