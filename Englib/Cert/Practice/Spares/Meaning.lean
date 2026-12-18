/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Spares
public import Englib.Practice.Spares

/-!
# Spares certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSpares.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The chance that every stock lasts the period is at least the target.** -/
theorem VerifiedSpares.enough (V : VerifiedSpares) :
    (V.target : ℝ) ≤ ∏ i, Spares.lastChance (V.m i) (V.s i) := by
  have h_V_ok := V.ok
  simp only [Englib.Spares.CheckQ_eq] at h_V_ok
  exact Spares.target_le h_V_ok

end Englib.Cert
