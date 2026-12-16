/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Deadweight: definitions

The definitions of `Englib.Maritime.Deadweight` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401502`
-/

@[expose] public section

namespace Englib

namespace Deadweight

/-- Deadweight `Δ − L` (t). Over `Rat`, the model's `deadweight` (`deadweightQ_eq`). -/
def deadweightQ (Δ L : Rat) : Rat := Δ - L

/-- Cargo capacity `Δ − L − c` (t). Over `Rat`, the model's `cargo` (`cargoQ_eq`). -/
def cargoQ (Δ L c : Rat) : Rat := deadweightQ Δ L - c

end Deadweight

end Englib
