/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Risk
public import Englib.Practice.Risk

/-!
# Risk certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRisk.accident_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The chance of the accident is at most the limit**, each cause being the set of its parts. -/
theorem VerifiedRisk.accident_le (V : VerifiedRisk) {p : Fin V.n → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (hp : ∀ i, p i ≤ V.data.part i) :
    Risk.accident p (V.data.causes.map List.toFinset) ≤ V.data.limit :=
  Risk.Study.ok (Risk.ListStudy.check V.ok) h0 hp

end Englib.Cert
