/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.BoxStack
public import Englib.Manufacturing.Packaging

/-!
# Box stacking certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBoxStack.holds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The bottom box holds the stack**, and every lower stack. -/
theorem VerifiedBoxStack.holds (V : VerifiedBoxStack) {m : ℕ} (h : m ≤ V.n) :
    V.s * Packaging.bottomLoad m V.w ≤ V.bct := by
  obtain ⟨hw, hs, hc⟩ := V.ok
  refine le_trans ?_ hc
  unfold Packaging.bottomLoad
  have : (m : ℚ) ≤ V.n := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hw.le) hs.le

end Englib.Cert
