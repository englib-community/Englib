/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.AtomicLayer
public import Englib.Nanotechnology.AtomicLayer

/-!
# Atomic layer deposition certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAld.reaches`.
* `Cert.VerifiedAld.least_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The film is at least the target.** -/
theorem VerifiedAld.reaches (V : VerifiedAld) : V.t ≤ V.n * V.g := V.ok.2

/-- The recipe uses at least the fewest cycles that work. -/
theorem VerifiedAld.least_le (V : VerifiedAld) : AtomicLayer.cycles V.t V.g ≤ V.n :=
  AtomicLayer.cycles_least V.ok.1 V.ok.2

end Englib.Cert
