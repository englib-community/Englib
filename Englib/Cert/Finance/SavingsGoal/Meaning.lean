/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.SavingsGoal
public import Englib.Finance.Savings

/-!
# Savings goal certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSavingsGoal.reached`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The goal is reached**, at this rate and any higher one. -/
theorem VerifiedSavingsGoal.reached (V : VerifiedSavingsGoal) {r' : ℚ} (h : V.r ≤ r') :
    V.goal ≤ Savings.compound V.P r' V.n :=
  V.ok.2.2.trans (Savings.compound_mono V.ok.1 V.ok.2.1 h V.n)

end Englib.Cert
