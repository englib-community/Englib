/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.SpaceCharge
public import Englib.Materials.SpaceCharge

/-!
# Space-charge-limited current certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSpaceCharge.carries`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The film carries at least the current claimed**; the mobility read back is the one given. -/
theorem VerifiedSpaceCharge.carries (V : VerifiedSpaceCharge) (heps : V.eps ≠ 0) (hV : V.Vv ≠ 0) :
    V.J ≤ SpaceCharge.current V.eps V.mu V.Vv V.L ∧
      SpaceCharge.mobility (SpaceCharge.current V.eps V.mu V.Vv V.L) V.eps V.Vv V.L = V.mu :=
  ⟨V.ok.2, SpaceCharge.mobility_current heps hV V.ok.1.ne' V.mu⟩

end Englib.Cert
