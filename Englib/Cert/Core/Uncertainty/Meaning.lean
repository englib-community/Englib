/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Uncertainty
public import Englib.Core.Uncertainty

/-!
# Tolerance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTolerance.mem`.
-/

@[expose] public section

open Finset Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The sum is within its limits.** -/
theorem VerifiedTolerance.mem (V : VerifiedTolerance) {x : Fin V.n → ℝ}
    (hx : ∀ i, |x i - V.stack.nominal i| ≤ V.stack.tolerance i) :
    (V.stack.low : ℝ) ≤ ∑ i, (V.stack.weight i : ℝ) * x i ∧
      ∑ i, (V.stack.weight i : ℝ) * x i ≤ V.stack.high :=
        Uncertainty.Stack.mem (Uncertainty.Stack.CheckQ_eq V.stack ▸ V.ok) hx

end Englib.Cert
