/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.FibreLink
public import Englib.Communications.FibreLink

/-!
# Fibre link certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFibre.works`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The received power is at least the sensitivity plus the margin**, also for any shorter
link. -/
theorem VerifiedFibre.works (V : VerifiedFibre) {L : ℚ} (h : L ≤ V.L) :
    V.s + V.m ≤ FibreLink.received V.P V.α L V.S := by
  have h_V_ok := V.ok
  simp only [Englib.FibreLink.receivedQ_eq] at h_V_ok
  have := h_V_ok.2
  have := mul_le_mul_of_nonneg_left h h_V_ok.1.le
  unfold FibreLink.received at *
  linarith

end Englib.Cert
