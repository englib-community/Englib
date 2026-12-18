/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Bond prices: definitions

The definitions of `Englib.Finance.Bond` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350202`
-/

@[expose] public section

namespace Englib

namespace Bond

/-- Price: coupon `c`, face value `F`, yield `y`, years `n`.
Over `Rat`, the model's `price` (`priceQ_eq`). -/
def priceQ (c F y : Rat) (n : Nat) : Rat :=
  (List.ofFn fun (j : Fin n) => (fun k : Nat => c / (1 + y) ^ (k + 1)) j).sum + F / (1 + y) ^ n

end Bond

end Englib
