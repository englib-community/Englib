/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.Egress
public import Englib.Building.Egress

/-!
# Egress width certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEgress.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The exits serve all the occupants.** -/
theorem VerifiedEgress.enough (V : VerifiedEgress) : V.P ≤ Egress.capacity V.W V.w :=
  (Egress.enough_iff V.ok.1).2 V.ok.2

end Englib.Cert
