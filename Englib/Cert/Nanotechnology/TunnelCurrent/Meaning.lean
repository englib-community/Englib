/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.TunnelCurrent
public import Englib.Core.Elementary.Exp
public import Englib.Nanotechnology.Tunneling

/-!
# Tunnel current certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTunnelCurrent.current_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The current is at most the claim**, across this gap and any wider one. -/
theorem VerifiedTunnelCurrent.current_le (V : VerifiedTunnelCurrent) {e : ℝ} (h : (V.d : ℝ) ≤ e) :
    Tunneling.current V.I0 V.kappa e ≤ V.Imax := by
  have h_V_ok := V.ok
  simp only [TunnelCurrentCheck, Englib.ExpBounds.expHiQ_eq] at h_V_ok
  obtain ⟨hI, hk, hc⟩ := h_V_ok
  have hI' : (0 : ℝ) ≤ V.I0 := by exact_mod_cast hI
  have hk' : (0 : ℝ) ≤ V.kappa := by exact_mod_cast hk
  have e1 := ExpBounds.le_expHi (-(2 * V.kappa * V.d))
  have hc' : ((V.I0 * ExpBounds.expHi (-(2 * V.kappa * V.d)) : ℚ) : ℝ) ≤ (V.Imax : ℝ) := by
    exact_mod_cast hc
  push_cast at e1 hc'
  refine le_trans (Tunneling.current_anti hI' hk' h) ?_
  unfold Tunneling.current
  exact le_trans (mul_le_mul_of_nonneg_left e1 hI') hc'

end Englib.Cert
