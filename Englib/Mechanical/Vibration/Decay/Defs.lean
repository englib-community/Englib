/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Decay of free linear vibration: definitions

The definitions of `Englib.Mechanical.Vibration.Decay` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace LinearVibration

/-- First-order matrix `[[0, I], [−M⁻¹ K, −M⁻¹ C]]` of `M ẍ + C ẋ + K x = 0`, from `M⁻¹`, `C`
and `K` of `n` degrees of freedom as functions. Over `Rat`, the model's `firstOrder`
(`firstOrderQ_eq`); written by hand. -/
def firstOrderQ {n : Nat} (Minv C K : Fin n → Fin n → Rat) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → Rat :=
  MatQ.fromBlocks (fun _ _ => 0) MatQ.one (MatQ.neg (MatQ.mul Minv K))
    (MatQ.neg (MatQ.mul Minv C))

end LinearVibration

end Englib
