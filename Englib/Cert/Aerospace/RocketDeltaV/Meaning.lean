/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.RocketDeltaV
public import Englib.Core.Elementary.Exp
public import Englib.Aerospace.Flight

/-!
# Rocket Δv certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRocketDeltaV.dv_le`.
* `Cert.VerifiedRocketDeltaV.gain`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The speed gain is at least the claim**: `Δv ≤ u ln(m₀ / m_f)`. -/
theorem VerifiedRocketDeltaV.dv_le (V : VerifiedRocketDeltaV) :
    (V.dv : ℝ) ≤ V.u * Real.log (V.m0 / V.mf) := by
  have h_V_ok := V.ok
  simp only [RocketDeltaVCheck, Englib.ExpBounds.expHiQ_eq] at h_V_ok
  obtain ⟨hu, hm, hle, h⟩ := h_V_ok
  have hu' : (0 : ℝ) < V.u := by exact_mod_cast hu
  have hm' : (0 : ℝ) < V.mf := by exact_mod_cast hm
  have hle' : (V.mf : ℝ) ≤ V.m0 := by exact_mod_cast hle
  have e := ExpBounds.le_expHi (V.dv / V.u)
  have h' : ((ExpBounds.expHi (V.dv / V.u) : ℚ) : ℝ) ≤ ((V.m0 / V.mf : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at e h'
  rw [mul_comm, ← div_le_iff₀ hu', Real.le_log_iff_exp_le (div_pos (by linarith) hm')]
  exact e.trans h'

end Englib.Cert

namespace Englib.Cert


/-- **Every rocket that obeys the rocket equation gains at least `Δv`** while its mass falls from
`m₀` to `m_f`. -/
theorem VerifiedRocketDeltaV.gain (V : VerifiedRocketDeltaV) {m m' v : ℝ → ℝ} {s t : ℝ}
    (hr : Flight.IsRocket V.u m m' v) (hs : m s = V.m0) (ht : m t = V.mf) :
    (V.dv : ℝ) ≤ v t - v s := by
  rw [hr.speed_eq s t, hs, ht]
  exact V.dv_le

end Englib.Cert
