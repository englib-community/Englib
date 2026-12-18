/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Pharmacokinetics: accumulation under repeated dosing: definitions

The definitions of `Englib.Biomedical.Pharmacokinetics` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

namespace Englib

namespace Dosing

/-- Peak concentration just after dose `n + 1`: `d (1 + r + ⋯ + rⁿ)`.
Over `Rat`, the model's `peak` (`peakQ_eq`). -/
def peakQ (d r : Rat) (n : Nat) : Rat :=
  d * (List.ofFn fun (j : Fin (n + 1)) => (fun i : Nat => r ^ i) j).sum

variable {d r : Rat}

end Dosing

end Englib
