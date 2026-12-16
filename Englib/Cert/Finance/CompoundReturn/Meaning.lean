/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.CompoundReturn
public import Englib.Finance.Returns

/-!
# Compounded return certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCompoundReturn.compound_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The returns compound to at least the claim**, in either order, and at most to the mean
compounded twice. -/
theorem VerifiedCompoundReturn.compound_ge (V : VerifiedCompoundReturn) :
    V.R ≤ Returns.compound V.r2 V.r1 ∧ 1 + V.R ≤ (1 + (V.r1 + V.r2) / 2) ^ 2 := by
  have h : V.R ≤ Returns.compound V.r1 V.r2 := V.ok
  refine ⟨Returns.compound_comm V.r1 V.r2 ▸ h, ?_⟩
  linarith [Returns.compound_le V.r1 V.r2]

end Englib.Cert
