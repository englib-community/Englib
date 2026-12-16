/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Project planning: definitions

The definitions of `Englib.Manufacturing.Schedule` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401404`
-/

@[expose] public section

namespace Englib

namespace Industrial

/-- Tasks with durations; `(i, j)` in `before` means that `i` ends before `j` starts. -/
structure Project (n : Nat) where
  /-- Durations. -/
  duration : Fin n → Rat
  /-- Dependencies. -/
  before : List (Fin n × Fin n)

namespace Project

variable {n : Nat} (p : Project n)

/-- The starts respect the dependencies and everything ends by `finish`. -/
def Feasible (start : Fin n → Rat) (finish : Rat) : Prop :=
  (∀ i, 0 ≤ start i) ∧ (∀ i, start i + p.duration i ≤ finish) ∧
    ∀ e ∈ p.before, start e.1 + p.duration e.1 ≤ start e.2

instance decidableFeasible (start : Fin n → Rat) (finish : Rat) :
    Decidable (p.Feasible start finish) := by unfold Feasible; infer_instance

/-- Consecutive tasks depend on each other. -/
def Path : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => (a, b) ∈ p.before ∧ Path (b :: t)

/-- `Path` can be decided. -/
def decPath : (l : List (Fin n)) → Decidable (p.Path l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: t =>
    have := decPath (b :: t)
    inferInstanceAs (Decidable ((a, b) ∈ p.before ∧ p.Path (b :: t)))

instance decidablePath (l : List (Fin n)) : Decidable (p.Path l) := p.decPath l

/-- Duration of a chain. -/
def chain (l : List (Fin n)) : Rat := (l.map p.duration).sum

variable {p}

variable (p)

/-- **Exact check**: the plan is possible and a chain takes as long. -/
def Check (start : Fin n → Rat) (finish : Rat) (critical : List (Fin n)) : Prop :=
  critical ≠ [] ∧ (∀ i, 0 ≤ p.duration i) ∧ p.Feasible start finish ∧ p.Path critical ∧
    p.chain critical = finish

instance decidableCheck (start : Fin n → Rat) (finish : Rat) (critical : List (Fin n)) :
    Decidable (p.Check start finish critical) := by unfold Check; infer_instance

variable {p}

end Project

end Industrial

end Englib
