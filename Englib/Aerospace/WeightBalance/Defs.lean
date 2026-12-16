/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Weight and balance: definitions

The definitions of `Englib.Aerospace.WeightBalance` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400199`
-/

@[expose] public section

namespace Englib

namespace WeightBalance

/-- Total mass (kg) of the items `m i`. Over `Rat`, the model's `mass` (`massQ_eq`). -/
def massQ {n : Nat} (m : Fin n → Rat) : Rat := (List.ofFn fun i => m i).sum

/-- Total moment (kg m): each mass times its arm `x i` (m from the datum).
Over `Rat`, the model's `moment` (`momentQ_eq`). -/
def momentQ {n : Nat} (m x : Fin n → Rat) : Rat := (List.ofFn fun i => m i * x i).sum

/-- Centre of gravity (m from the datum). Over `Rat`, the model's `cg` (`cgQ_eq`). -/
def cgQ {n : Nat} (m x : Fin n → Rat) : Rat := momentQ m x / massQ m

end WeightBalance

end Englib
