/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.Ventilation
public import Englib.Building.Ventilation

/-!
# Ventilation flow certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedVentilation.meets`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The flow meets both parts of the requirement.** -/
theorem VerifiedVentilation.meets (V : VerifiedVentilation) : V.n * V.V ≤ V.Q ∧ V.q * V.p ≤ V.Q :=
  Ventilation.ok_iff.1 V.ok

end Englib.Cert
