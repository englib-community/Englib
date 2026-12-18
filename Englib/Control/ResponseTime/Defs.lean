/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Response times of a control task: definitions

The definitions of `Englib.Control.ResponseTime` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace ResponseTime

/-- `⌈r / h⌉` as a natural number (`0` if negative): the model's `delaySamples` over `Rat`
(`delaySamplesQ_eq`); written by hand. -/
def delaySamplesQ (h r : Rat) : Nat := (-(-(r / h)).floor).toNat

/-- The loop with jitter over `Rat`, as a function: the model's `StateSpace.jitterLoop`
(`jitterLoopQ_eq`); written by hand. Its state is the plant state and the last `D` commands;
the mode `d` (a delay of `d + 1` samples) applies slot `d`. -/
def jitterLoopQ {n m : Nat} (A : Fin n → Fin n → Rat) (B : Fin n → Fin m → Rat)
    (Kg : Fin m → Fin n → Rat) (D : Nat) (d : Fin D) :
    Fin n ⊕ Fin D × Fin m → Fin n ⊕ Fin D × Fin m → Rat
  | .inl i, .inl j => A i j
  | .inl i, .inr (t, b) => if t = d then B i b else 0
  | .inr (s, a), .inl j => if s.val = 0 then Kg a j else 0
  | .inr (s, a), .inr (t, b) => if s.val = t.val + 1 ∧ b = a then 1 else 0

end ResponseTime

end Englib
