/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.Routing
public import Englib.Communications.Routing

/-!
# Route certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRoute.shortest`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **No route is shorter.** -/
theorem VerifiedRoute.shortest (V : VerifiedRoute) {r : List (ℕ × ℕ × ℚ)}
    (h : V.data.IsRoute r V.start V.finish) :
    Routing.Network.length V.route ≤ Routing.Network.length r :=
  Routing.Network.shortest V.ok h

end Englib.Cert
