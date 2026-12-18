/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# C:N ratio of compost: definitions

The definitions of `Englib.EnvironmentalBiotech.Compost` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410399`
-/

@[expose] public section

namespace Englib

namespace Compost

/-- C:N ratio of a mix: `∑ mᵢ cᵢ / ∑ mᵢ nᵢ`. Over `Rat`, the model's `ratio` (`ratioQ_eq`). -/
def ratioQ {k : Nat} (m c n : Fin k → Rat) : Rat :=
  ((List.ofFn fun i => m i * c i).sum) / (List.ofFn fun i => m i * n i).sum

end Compost

end Englib
