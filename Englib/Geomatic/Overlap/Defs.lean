/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Forward overlap of aerial photographs: definitions

The definitions of `Englib.Geomatic.Overlap` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401304`
-/

@[expose] public section

namespace Englib

namespace Overlap

/-- Ground length covered (m): image side `s` (mm), height `H` (m), focal length `f` (mm).
Over `Rat`, the model's `coverage` (`coverageQ_eq`). -/
def coverageQ (s H f : Rat) : Rat := s * H / f

/-- Forward overlap: air base `B` (m). Over `Rat`, the model's `overlap` (`overlapQ_eq`). -/
def overlapQ (B s H f : Rat) : Rat := 1 - B * f / (s * H)

end Overlap

end Englib
