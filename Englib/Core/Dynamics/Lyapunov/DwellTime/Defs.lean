/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.Lyapunov.Discrete.Defs
public import Englib.Core.Dynamics.StateSpace.Defs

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

end Englib

namespace Englib

section Count

variable {μ : Type} [DecidableEq μ]

/-- The number of switches of `s` before step `k`: the `j < k` with `s (j + 1) ≠ s j`.
Over `Rat`, the model's `switchCount` (`switchCountQ_eq`). -/
def switchCountQ (s : Nat → μ) (k : Nat) : Nat :=
  (List.ofFn fun (j : Fin k) => (fun j : Nat => if s (j + 1) ≠ s j then 1 else 0) j).sum

end Count

end Englib
