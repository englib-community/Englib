/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.CardiacOutput
public import Englib.Biomedical.BloodFlow

/-!
# Cardiac output certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCardiacOutput.flow_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every flow that balances the oxygen is at least the claim.** -/
theorem VerifiedCardiacOutput.flow_ge (V : VerifiedCardiacOutput) {F : ℚ}
    (h : F * V.ca = F * V.cv + V.use) : V.Q ≤ F := by
  rw [Blood.fick h (sub_ne_zero.2 V.ok.1.ne')]
  exact V.ok.2

end Englib.Cert
