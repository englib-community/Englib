/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Cardiac output by indicator dilution: definitions

The definitions of `Englib.Biomedical.Dilution` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400399`
-/

@[expose] public section

namespace Englib

namespace Dilution

/-- Area under the sampled curve. Over `Rat`, the model's `area` (`areaQ_eq`). -/
def areaQ {n : Nat} (Δt : Rat) (c : Fin n → Rat) : Rat := Δt * (List.ofFn fun i => c i).sum

/-- Flow: dose `m` over the area. Over `Rat`, the model's `flow` (`flowQ_eq`). -/
def flowQ {n : Nat} (m Δt : Rat) (c : Fin n → Rat) : Rat := m / areaQ Δt c

end Dilution

end Englib
