/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.MixUps
public import Englib.Practice.MixUps

/-!
# Mix-up certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMixUps.no_swap`.
* `Cert.VerifiedMixUps.right_way`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **In a zone, two parts with the same fit are the same part.** -/
theorem VerifiedMixUps.no_swap (V : VerifiedMixUps) {z : ℕ} (hz : z < V.zones.size)
    {a b : Fin V.n} (ha : a ∈ V.zones.getD z #[]) (hb : b ∈ V.zones.getD z #[])
    (hab : V.key a = V.key b) : a = b :=
  MixUps.no_swap V.ok hz ha hb hab

/-- **Every part works either way round or fits one way only.** -/
theorem VerifiedMixUps.right_way (V : VerifiedMixUps) (a : Fin V.n) :
    V.way a = .any ∨ V.way a = .keyed :=
  MixUps.right_way V.ok a

end Englib.Cert
