/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Microbial growth (Monod): definitions

The definitions of `Englib.IndustrialBiotech.Monod` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310605`
-/

@[expose] public section

namespace Englib

namespace Monod

/-- Specific growth rate (1/h). Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (μmax Ks S : Rat) : Rat := μmax * S / (Ks + S)

/-- Biomass made when the substrate falls from `S₀` to `S`.
Over `Rat`, the model's `biomass` (`biomassQ_eq`). -/
def biomassQ (Y S₀ S : Rat) : Rat := Y * (S₀ - S)

end Monod

end Englib
