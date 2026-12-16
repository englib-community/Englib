/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.FreshWater
public import Englib.Maritime.FreshWater

/-!
# Draught certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDraught.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **In any water at least as dense as `lowestDensity`, the draught is at most the largest
one.** -/
theorem VerifiedDraught.within (V : VerifiedDraught) {d : ℚ} (h : V.ρmin ≤ d) :
    FreshWater.draught V.T V.ρ d ≤ V.Tmax := by
  obtain ⟨h0, hT, hρ, hok⟩ := V.ok
  exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hT hρ) h0 h) hok

end Englib.Cert
