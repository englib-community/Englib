/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.MooringWind
public import Englib.Maritime.Mooring

/-!
# Mooring wind load certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMooringWind.holds`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The wind load is at most the capacity**, in this wind and any lighter one. -/
theorem VerifiedMooringWind.holds (V : VerifiedMooringWind) {v' : ℚ} (h0 : 0 ≤ v')
    (h : v' ≤ V.v) : Mooring.windLoad V.Cd V.rho V.A v' ≤ V.F :=
  (Mooring.windLoad_mono V.ok.1 h0 h).trans V.ok.2.2

end Englib.Cert
