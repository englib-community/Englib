/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Tiny vibrating beams: definitions

The definitions of `Englib.Nanotechnology.Cantilever` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401803`
-/

@[expose] public section

namespace Englib

namespace Cantilever

/-- Square of the frequency: stiffness `E w t³ / (4 L³)` of the tip over the moving mass
`a ρ w t L` (stiffness `E`, density `ρ`, width `w`, thickness `t`, length `L`).
Over `Rat`, the model's `freqSq` (`freqSqQ_eq`). -/
def freqSqQ (E ρ a w t L : Rat) : Rat := E * w * t ^ 3 / (4 * L ^ 3) / (a * ρ * w * t * L)

end Cantilever

end Englib
