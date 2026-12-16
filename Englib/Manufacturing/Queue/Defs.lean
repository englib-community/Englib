/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Waiting lines: definitions

The definitions of `Englib.Manufacturing.Queue` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401404`
-/

@[expose] public section

namespace Englib

namespace Queue

namespace IsSteady

end IsSteady

/-- Line with few places. -/
structure Line where
  /-- Largest arrival rate. -/
  arrive : Rat
  /-- Smallest service rate. -/
  serve : Rat
  /-- Places, the one being served included. -/
  places : Nat
  /-- Largest allowed share of customers lost. -/
  lost : Rat

namespace Line

variable (c : Line)

/-- Load. -/
def load : Rat := c.arrive / c.serve

variable {c}

end Line

end Queue

end Englib
