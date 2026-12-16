/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.FaultSpread
public import Englib.Practice.FaultSpread
public import Std.Data.HashMap.Basic

/-!
# Fault-spread certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFaultSpread.safe`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **No fault reaches a hazard.** -/
theorem VerifiedFaultSpread.safe (V : VerifiedFaultSpread) {i : Fin V.n}
    (h : V.net.hazard i = true) : ¬ V.net.Reach i := FaultSpread.Net.no_hazard V.ok h

end Englib.Cert
