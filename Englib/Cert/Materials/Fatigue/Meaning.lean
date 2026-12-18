/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.Fatigue
public import Englib.Materials.Fatigue

/-!
# Fatigue certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFatigue.damage_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The damage is within the limit.** -/
theorem VerifiedFatigue.damage_le (V : VerifiedFatigue) :
    Fatigue.damage V.curve V.history ≤ V.limit := V.ok.2.2

end Englib.Cert
