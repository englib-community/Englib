/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Truss.Equilibrium
public import Englib.Civil.Truss.Equilibrium

/-!
# Equilibrium: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTruss.force_balance`.
* `Cert.checkJson_sound`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- Loads plus reactions of any verified certificate sum to zero. -/
theorem VerifiedTruss.force_balance (V : VerifiedTruss) :
    ∑ i, (V.sol.P i + V.sol.r i) = 0 :=
  ((TrussSolution.ValidQ_iff _).1 V.valid).1.force_balance

/-- **Soundness**: if the checker accepts, a proof-carrying `VerifiedTruss`
was produced from the input. -/
theorem checkJson_sound (s : String) (h : checkJson s = true) :
    ∃ V : VerifiedTruss, verifyJson s = .ok V := by
  unfold checkJson at h
  cases hv : verifyJson s with
  | error e => simp [hv, Except.toBool] at h
  | ok V => exact ⟨V, rfl⟩

end Englib.Cert
