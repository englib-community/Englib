/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.RealRate
public import Englib.Finance.RealRate

/-!
# Real interest rate certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRealRate.real_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The real rate is at least the claim**, and Fisher's relation holds. -/
theorem VerifiedRealRate.real_ge (V : VerifiedRealRate) :
    V.r ≤ RealRate.real V.i V.p ∧ (1 + RealRate.real V.i V.p) * (1 + V.p) = 1 + V.i :=
  ⟨V.ok.2, RealRate.real_mul V.ok.1⟩

end Englib.Cert
