/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetFloat
public import Englib.Core.NeuralNet.Rounded

/-!
# Bounds on a ReLU network run in floating point: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReluFloat.mem`.
-/

@[expose] public section

open Englib.NeuralNet
open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every input in the box gives, in floating point, outputs within the claimed bounds**:
for every output `y` the network may give when run with the certificate's precisions (`EvalF`:
products rounded to nearest in their format or exact, sums in any order and grouping, with or
without fused multiply-add, outputs rounded or not). -/
theorem VerifiedReluFloat.mem (V : VerifiedReluFloat) {x y : List ℚ} (hx : InBox V.I.l V.I.u x)
    (hy : EvalF V.P V.I.net x y) : InBox V.I.A V.I.B y :=
  evalF_mem_of_cells V.P V.I.net V.ok.1 V.ok.2.1 V.ok.2.2 hx hy

end Englib.Cert
