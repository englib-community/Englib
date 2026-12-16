/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNet
public import Englib.Core.NeuralNet

/-!
# Neural network output bounds certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReluBounds.mem`.
-/

@[expose] public section

open Englib.NeuralNet
open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every input in the box gives outputs within the claimed bounds.** -/
theorem VerifiedReluBounds.mem (V : VerifiedReluBounds) {x : List ℚ} (hx : InBox V.l V.u x) :
    InBox V.A V.B (eval V.net x) :=
  eval_mem_of_cells V.net V.ok.1 V.ok.2.1 V.ok.2.2 hx

end Englib.Cert
