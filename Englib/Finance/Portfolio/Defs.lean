/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Two-asset portfolios: definitions

The definitions of `Englib.Finance.Portfolio` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350208`
-/

@[expose] public section

namespace Englib

namespace Portfolio

/-- Variance of the portfolio: share `w`, volatilities `s₁`, `s₂`, correlation `ρ`.
Over `Rat`, the model's `variance` (`varianceQ_eq`). -/
def varianceQ (w s₁ s₂ ρ : Rat) : Rat :=
  w ^ 2 * s₁ ^ 2 + (1 - w) ^ 2 * s₂ ^ 2 + 2 * w * (1 - w) * ρ * s₁ * s₂

end Portfolio

end Englib
