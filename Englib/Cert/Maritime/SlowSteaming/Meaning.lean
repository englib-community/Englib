/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.SlowSteaming
public import Englib.Maritime.SlowSteaming

/-!
# Voyage fuel certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedVoyage.trip_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The voyage uses at most the fuel on board**, at every speed `0 < W ≤ V`. -/
theorem VerifiedVoyage.trip_le (C : VerifiedVoyage) {W : ℚ} (h0 : 0 < W) (hW : W ≤ C.V) :
    SlowSteaming.trip C.k W C.d ≤ C.F :=
  (SlowSteaming.trip_mono C.ok.1 C.ok.2.2.1 h0 hW).trans C.ok.2.2.2

end Englib.Cert
