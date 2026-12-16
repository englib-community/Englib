/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Sterile insect releases: definitions

The definitions of `Englib.EnvironmentalBiotech.SterileInsect` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410302`
-/

@[expose] public section

namespace Englib

namespace SterileInsect

/-- Share of fertile matings: wild males `W`, sterile males `S`.
Over `Rat`, the model's `fertile` (`fertileQ_eq`). -/
def fertileQ (W S : Rat) : Rat := W / (W + S)

end SterileInsect

end Englib
