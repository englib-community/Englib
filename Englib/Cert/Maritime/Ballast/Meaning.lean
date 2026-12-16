/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.Ballast
public import Englib.Maritime.Submersible

/-!
# Submersible ballast certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBallast.hangs`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **With the ballast needed the craft hangs still, and the tanks hold it**, in this water and in
any less dense water. -/
theorem VerifiedBallast.hangs (V : VerifiedBallast) {ρ : ℚ} (h : ρ ≤ V.rho) :
    V.m + Submersible.ballast V.rho V.V V.m = V.rho * V.V ∧ Submersible.ballast ρ V.V V.m ≤ V.B :=
  ⟨Submersible.neutral _ _ _, (Submersible.ballast_mono V.ok.1 h).trans V.ok.2.2⟩

end Englib.Cert
