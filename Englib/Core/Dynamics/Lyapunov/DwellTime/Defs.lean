/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Switching slowly enough: dwell time: definitions

The definitions of `Englib.Core.Dynamics.Lyapunov.DwellTime` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

section Count

variable {μ : Type} [DecidableEq μ]

/-- **Dwell time** `τ`: any two switches (`s (j + 1) ≠ s j`) are at least `τ` steps apart. -/
def HasDwellTime (s : Nat → μ) (τ : Nat) : Prop :=
  ∀ j i, s (j + 1) ≠ s j → s (i + 1) ≠ s i → j < i → j + τ ≤ i

end Count

namespace StateSpace

namespace DwellTimeCert

end DwellTimeCert

end StateSpace

end Englib
