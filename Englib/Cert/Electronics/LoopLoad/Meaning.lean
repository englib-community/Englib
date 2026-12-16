/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.LoopLoad
public import Englib.Electronics.CurrentLoop

/-!
# Current loop load certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLoopLoad.drop_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The loop drops at most what the supply leaves the transmitter** at full scale. -/
theorem VerifiedLoopLoad.drop_le (V : VerifiedLoopLoad) : V.R * V.I1 ≤ V.Vs - V.Vmin :=
  CurrentLoop.drop_le V.ok.1 V.ok.2

end Englib.Cert
