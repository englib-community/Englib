/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.UpwindCourant
public import Englib.FluidThermal.Numerics.Upwind

/-!
# Upwind scheme step certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedUpwindCourant.bounded`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every step makes no new highs or lows**, whatever the values. -/
theorem VerifiedUpwindCourant.bounded (V : VerifiedUpwindCourant) (uL u : ℚ) :
    min uL u ≤ Upwind.step (V.c * V.dt / V.dx) uL u ∧
      Upwind.step (V.c * V.dt / V.dx) uL u ≤ max uL u :=
  Upwind.step_mem V.ok.2.1 V.ok.2.2

end Englib.Cert
