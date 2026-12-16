/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Electric
public import Englib.Automotive.Electric

/-!
# Electric car range certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEvRange.range_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The car goes at least the distance claimed**, at every steady speed `w` from 0 to the one
given. -/
theorem VerifiedEvRange.range_ge (V : VerifiedEvRange) {w : ℚ} (h0 : 0 ≤ w) (hw : w ≤ V.v) :
    V.R ≤ Electric.range V.E V.c V.k w :=
  V.ok.2.2.2.2.trans (Electric.range_anti V.ok.1 V.ok.2.1 V.ok.2.2.1 h0 hw)

end Englib.Cert
