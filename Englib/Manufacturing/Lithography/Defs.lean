/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Optical lithography: definitions

The definitions of `Englib.Manufacturing.Lithography` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401410`
-/

@[expose] public section

namespace Englib

namespace Lithography

/-- Smallest printable feature. Over `Rat`, the model's `resolution` (`resolutionQ_eq`). -/
def resolutionQ (k₁ w NA : Rat) : Rat := k₁ * w / NA

/-- Depth of focus. Over `Rat`, the model's `depthOfFocus` (`depthOfFocusQ_eq`). -/
def depthOfFocusQ (k₂ w NA : Rat) : Rat := k₂ * w / NA ^ 2

end Lithography

end Englib
