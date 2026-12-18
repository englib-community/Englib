/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Waiting for radioactivity to decay below a limit: definitions

The definitions of `Englib.Resources.Nuclear.Decay` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib.Decay

/-- What is left of `A₀` after `t`, counting whole half-lives only: `A₀ / 2^⌊t/T⌋`.
Over `Rat`, the model's `leftBound` (`leftBoundQ_eq`). -/
def leftBoundQ (A₀ T t : Rat) : Rat := A₀ / 2 ^ (t / T).floor.toNat

/-- **The exact check**: half-lives positive, amounts not negative, `t ≥ 0`, and the bounds add
up to at most `limit`. Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ {n : Nat} (A₀ T : Fin n → Rat) (t limit : Rat) : Prop :=
  0 ≤ t ∧ (∀ i, 0 ≤ A₀ i ∧ 0 < T i) ∧ (List.ofFn fun i => leftBoundQ (A₀ i) (T i) t).sum ≤ limit

instance {n : Nat} (A₀ T : Fin n → Rat) (t limit : Rat) : Decidable (CheckQ A₀ T t limit) := by
  unfold CheckQ; infer_instance

end Englib.Decay
