/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Printing in layers: definitions

The definitions of `Englib.Manufacturing.Additive` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401401`
-/

@[expose] public section

namespace Englib

namespace Additive

/-- Number of layers, `⌈h / t⌉`, as core Lean computes it. Over `Rat`, the model's `layers`
(`layersQ_eq`); written by hand. -/
def layersQ (h t : Rat) : Nat := (-(-(h / t)).floor).toNat

/-- Build time: layers times the time `τ` per layer. Over `Rat`, the model's `buildTime`
(`buildTimeQ_eq`); written by hand. -/
def buildTimeQ (h t τ : Rat) : Rat := layersQ h t * τ

end Additive

end Englib
