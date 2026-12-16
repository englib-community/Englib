/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.Stagnation
public import Englib.Aerospace.Stagnation

/-!
# Stagnation temperature certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStagnation.temp_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The stagnation temperature is at most the one claimed**, at every Mach number from 0 to
the one given (perfect gas with constant `γ`). -/
theorem VerifiedStagnation.temp_le (V : VerifiedStagnation) {m : ℚ} (h0 : 0 ≤ m)
    (hm : m ≤ V.M) : Stagnation.temp V.T V.γ m ≤ V.Tmax :=
  (Stagnation.temp_mono V.ok.1 V.ok.2.1 h0 hm).trans V.ok.2.2.2

end Englib.Cert
