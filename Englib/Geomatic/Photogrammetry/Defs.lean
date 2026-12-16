/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Aerial photos and drones: definitions

The definitions of `Englib.Geomatic.Photogrammetry` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401304`
-/

@[expose] public section

namespace Englib

namespace Photogrammetry

/-- Ground sample distance (m): height `H` (m), pixel `p` (m), focal length `f` (m).
Over `Rat`, the model's `gsd` (`gsdQ_eq`). -/
def gsdQ (H p f : Rat) : Rat := H * p / f

/-- Flying height (m) for a ground sample distance `g`.
Over `Rat`, the model's `height` (`heightQ_eq`). -/
def heightQ (g p f : Rat) : Rat := g * f / p

end Photogrammetry

end Englib
