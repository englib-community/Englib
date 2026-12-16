/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.FieldCapacity
public import Englib.OtherEngineering.FieldCapacity

/-!
# Field capacity certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFieldCapacity.covers`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The machine covers at least the area claimed**, and so faster. -/
theorem VerifiedFieldCapacity.covers (V : VerifiedFieldCapacity) {v' : ℚ} (h : V.v ≤ v') :
    V.a ≤ FieldCapacity.rate V.w v' V.e :=
  V.ok.2.2.trans (FieldCapacity.rate_mono V.ok.1 V.ok.2.1 h)

end Englib.Cert
