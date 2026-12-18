/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.HullGirder
public import Englib.Core.Elementary.RatAbs
public import Englib.Maritime.HullGirder

/-!
# Hull girder certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHull.stress_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **In every load case, the stress is at most the allowed stress.** -/
theorem VerifiedHull.stress_le (V : VerifiedHull) {p : ℚ × ℚ} (hp : p ∈ V.cases) :
    HullGirder.stress p.1 p.2 V.Z ≤ V.σa :=
  (HullGirder.stress_le_iff V.hZ).2 (by simpa only [Rat.abs_eq_abs] using V.ok p hp)

end Englib.Cert
