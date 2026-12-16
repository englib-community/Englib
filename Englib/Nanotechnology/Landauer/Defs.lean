/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Conductance of molecular junctions (Landauer): definitions

The definitions of `Englib.Nanotechnology.Landauer` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401802`
-/

@[expose] public section

namespace Englib

namespace Landauer

/-- Conductance of `N` channels with transmissions `T i`.
Over `Rat`, the model's `conductance` (`conductanceQ_eq`). -/
def conductanceQ {N : Nat} (G₀ : Rat) (T : Fin N → Rat) : Rat := G₀ * (List.ofFn fun i => T i).sum

end Landauer

end Englib
