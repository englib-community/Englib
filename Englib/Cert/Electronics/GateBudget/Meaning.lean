/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.GateBudget
public import Englib.Electronics.QuantumGates

/-!
# Quantum gate error budget certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedGateBudget.success_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The circuit succeeds at least with the probability claimed**, and so does any shorter one. -/
theorem VerifiedGateBudget.success_ge (V : VerifiedGateBudget) {m : ℕ} (h : m ≤ V.n) :
    V.s ≤ QuantumGates.success V.p m :=
  (QuantumGates.budget V.ok.2.1 V.ok.2.2).trans (QuantumGates.success_anti V.ok.1 V.ok.2.1 h)

end Englib.Cert
