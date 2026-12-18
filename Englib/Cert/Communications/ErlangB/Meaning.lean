/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.ErlangB
public import Englib.Communications.ErlangB

/-!
# Erlang certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedErlang.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **With these lines, or any more, the blocking stays below the target.** -/
theorem VerifiedErlang.enough (V : VerifiedErlang) {m : ℕ} (h : V.n ≤ m) :
    ErlangB.blocking V.E m ≤ V.b := by
  have h_V_ok := V.ok
  simp only [Englib.ErlangB.blockingQ_eq] at h_V_ok
  exact (ErlangB.blocking_anti h_V_ok.1 h).trans h_V_ok.2

end Englib.Cert
