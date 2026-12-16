/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Excess cancer risk from exposure: definitions

The definitions of `Englib.Environmental.CancerRisk` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401104`
-/

@[expose] public section

namespace Englib

namespace CancerRisk

/-- Chronic daily intake (mg/(kg day)). Over `Rat`, the model's `intake` (`intakeQ_eq`). -/
def intakeQ (C IR EF ED BW AT : Rat) : Rat := C * IR * EF * ED / (BW * AT)

/-- Excess lifetime risk: slope factor `SF` ((mg/(kg day))⁻¹).
Over `Rat`, the model's `risk` (`riskQ_eq`). -/
def riskQ (SF C IR EF ED BW AT : Rat) : Rat := SF * intakeQ C IR EF ED BW AT

end CancerRisk

end Englib
