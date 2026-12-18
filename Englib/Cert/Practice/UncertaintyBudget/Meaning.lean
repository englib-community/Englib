/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.UncertaintyBudget
public import Englib.Practice.UncertaintyBudget

/-!
# Uncertainty-budget certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedUncertaintyBudget.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The expanded uncertainty is at most the limit.** -/
theorem VerifiedUncertaintyBudget.within (V : VerifiedUncertaintyBudget) :
    (V.k : ℝ) * Real.sqrt (UncertaintyBudget.sumSq V.c V.u) ≤ V.limit :=
  UncertaintyBudget.expanded_le (UncertaintyBudget.check_of_checkB V.ok)

end Englib.Cert
