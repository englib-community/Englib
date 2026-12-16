/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.Escape
public import Englib.Core.Elementary.Sqrt
public import Englib.Aerospace.Flight

/-!
# Escape speed certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEscape.escapes`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The body escapes**: its energy is not negative at this distance and any greater one. -/
theorem VerifiedEscape.escapes (V : VerifiedEscape) {s : ℝ} (hs : (V.r : ℝ) ≤ s) :
    0 ≤ (V.v : ℝ) ^ 2 / 2 - V.mu / s := by
  obtain ⟨hm, hr, h⟩ := V.ok
  have hm' : (0 : ℝ) ≤ V.mu := by exact_mod_cast hm
  have hr' : (0 : ℝ) < V.r := by exact_mod_cast hr
  have h' : 2 * (V.mu : ℝ) / V.r ≤ V.v ^ 2 := by exact_mod_cast h
  refine Flight.escape.2 (le_trans ?_ h')
  exact div_le_div_of_nonneg_left (by positivity) hr' hs

end Englib.Cert
