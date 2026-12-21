/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Evacuation
public import Englib.Civil.Evacuation

/-!
# Evacuation of a building: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEvacuation.evacuates`, `Cert.VerifiedEvacuation.evacuated`,
  `Cert.VerifiedEvacuation.occ_nonneg`.
-/

@[expose] public section

open Englib.Evacuation

namespace Englib.Cert.VerifiedEvacuation

variable (V : VerifiedEvacuation)

/-- **The schedule takes everyone to a place of safety by step `T`**: flows within the links'
capacities, nobody leaving a space who is not in it, no space over its capacity, nobody still in
a link at the end, only places of safety occupied after the last step; and the `T` steps fit in
the time available. -/
theorem evacuates : V.B.Evacuates V.f V.T ∧ (V.T : ℚ) * V.step ≤ V.available :=
  ⟨Building.evacuates_of_evacBQ V.ok, V.in_time⟩

/-- **The places of safety then hold everyone who was inside at the start.** -/
theorem evacuated :
    ∑ i, (if V.B.exit i then V.B.occ V.f V.T i else 0) = ∑ i, V.B.init i :=
  V.evacuates.1.evacuated

/-- No space ever holds a negative number of people under the schedule. -/
theorem occ_nonneg : ∀ t ≤ V.T, ∀ i, 0 ≤ V.B.occ V.f t i :=
  V.evacuates.1.occ_nonneg

end Englib.Cert.VerifiedEvacuation
