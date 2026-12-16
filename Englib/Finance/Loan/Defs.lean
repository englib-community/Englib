/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Loans and the cost of energy: definitions

The definitions of `Englib.Finance.Loan` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350208`
-/

@[expose] public section

namespace Englib

namespace Loan

/-- What is still owed after `k` payments of `a`, for the loan `L` at the rate `r`.
Over `Rat`, the model's `balance` (`balanceQ_eq`). -/
def balanceQ (L r a : Rat) : Nat → Rat
  | 0 => L
  | k + 1 => balanceQ L r a k * (1 + r) - a

/-- Equal payment that repays the loan in `n` periods.
Over `Rat`, the model's `payment` (`paymentQ_eq`). -/
def paymentQ (L r : Rat) (n : Nat) : Rat := L * r * (1 + r) ^ n / ((1 + r) ^ n - 1)

/-- Discounted costs over discounted production.
Over `Rat`, the model's `levelCost` (`levelCostQ_eq`). -/
def levelCostQ {n : Nat} (r : Rat) (cost output : Fin n → Rat) : Rat :=
  ((List.ofFn fun t => cost t / (1 + r) ^ (t : Nat)).sum) /
    (List.ofFn fun t => output t / (1 + r) ^ (t : Nat)).sum

end Loan

end Englib
