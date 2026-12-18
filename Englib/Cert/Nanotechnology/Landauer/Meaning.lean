/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.Landauer
public import Englib.Nanotechnology.Landauer

/-!
# Landauer certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLandauer.required_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- The requirement is at most `N G₀`. -/
theorem VerifiedLandauer.required_le (V : VerifiedLandauer) : V.need ≤ V.N * V.G₀ := by
  have h_V_ok := V.ok
  simp only [Englib.Landauer.conductanceQ_eq] at h_V_ok
  exact h_V_ok.2.2.trans (Landauer.conductance_le h_V_ok.1 fun i => (h_V_ok.2.1 i).2)

end Englib.Cert
