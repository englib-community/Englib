/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Discounted cash flow: net present value and internal rate of return: definitions

The definitions of `Englib.Finance.DiscountedCashFlow` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350208`
-/

@[expose] public section

namespace Englib

variable {K : Type} {n : Nat}

/-- Net present value of the cash flows `c` at the rate `r`.
Over `Rat`, the model's `npv` (`npvQ_eq`). -/
def npvQ (r : Rat) (c : Fin n → Rat) : Rat := (List.ofFn fun t => c t / (1 + r) ^ (t : Nat)).sum

/-- Conventional cash flows: an outlay at `t = 0`, then non-negative cash
flows, at least one positive. Over `Rat`, the model's `Conventional` (`ConventionalQ_eq`). -/
def ConventionalQ (c : Fin n → Rat) : Prop :=
  (∃ h : 0 < n, c ⟨0, h⟩ < 0) ∧ (∀ t : Fin n, (t : Nat) ≠ 0 → 0 ≤ c t) ∧
    ∃ t : Fin n, (t : Nat) ≠ 0 ∧ 0 < c t

instance (c : Fin n → Rat) : Decidable (ConventionalQ c) := by
  unfold ConventionalQ; infer_instance

end Englib
