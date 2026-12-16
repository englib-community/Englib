/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Expected credit loss: definitions

The definitions of `Englib.Finance.ExpectedLoss` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350204`
-/

@[expose] public section

namespace Englib

namespace ExpectedLoss

/-- Expected loss: probability of default `pd`, loss given default `lgd`, exposure `ead`.
Over `Rat`, the model's `loss` (`lossQ_eq`). -/
def lossQ (pd lgd ead : Rat) : Rat := pd * lgd * ead

end ExpectedLoss

end Englib
