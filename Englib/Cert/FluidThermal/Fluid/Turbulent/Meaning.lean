/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.Fluid.Turbulent
public import Englib.FluidThermal.Fluid.Turbulent

/-!
# Pipe loss certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPipeLoss.loss_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open Fluid

/-- **The loss is allowed**, if evidence shows that the friction factor `f` respects the bound in
range. -/
theorem VerifiedPipeLoss.loss_le (V : VerifiedPipeLoss) {f : ℚ} (hf0 : 0 ≤ f)
    (hf : Validity.InHull V.tests (V.pipe.use V.others) → f ≤ V.pipe.friction) :
    headLoss f V.pipe.length V.pipe.diameter V.pipe.speed V.pipe.gravity ≤ V.pipe.allowed :=
  TurbulentPipe.loss_le V.ok hf0 hf

end Englib.Cert
