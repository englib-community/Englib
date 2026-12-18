/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Drift
public import Englib.Control.Drift

/-!
# Drift certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDrift.abs_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **No step goes beyond the limit.** -/
theorem VerifiedDrift.abs_le (V : VerifiedDrift) {x : ℕ → Fin V.n → ℝ} (hx : V.loop.Follows x)
    (k : ℕ) (i : Fin V.n) : |x k i| ≤ V.loop.limit i :=
  Drift.Loop.abs_le (V.loop.CheckQ_eq ▸ V.ok) hx k i

end Englib.Cert
