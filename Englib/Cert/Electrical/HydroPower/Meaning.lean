/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.HydroPower
public import Englib.Electrical.Generation.Hydro

/-!
# Hydro power certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHydroPower.power_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The plant gives at least the power claimed**, and so does the best flow `q`
(where `3 k q² = H`). -/
theorem VerifiedHydroPower.power_ge (V : VerifiedHydroPower) {q : ℚ} (hq : 0 ≤ q)
    (hH : 3 * V.k * q ^ 2 = V.H) :
    V.P ≤ Hydro.power V.eta V.rho V.g V.Qf (Hydro.netHead V.H V.k V.Qf) ∧
      V.P ≤ Hydro.power V.eta V.rho V.g q (Hydro.netHead V.H V.k q) := by
  obtain ⟨hc, hk, hQ, h⟩ := V.ok
  exact ⟨h, h.trans (Hydro.best_flow hc hk hq hQ hH)⟩

end Englib.Cert
