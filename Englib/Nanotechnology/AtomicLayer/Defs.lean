/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Atomic layer deposition: definitions

The definitions of `Englib.Nanotechnology.AtomicLayer` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401805`
-/

@[expose] public section

namespace Englib

namespace AtomicLayer

/-- Cycles to grow at least `t` at `g` per cycle, `⌈t / g⌉`, as core Lean computes it. Over
`Rat`, the model's `cycles` (`cyclesQ_eq`); written by hand. -/
def cyclesQ (t g : Rat) : Nat := (-(-(t / g)).floor).toNat

end AtomicLayer

end Englib
