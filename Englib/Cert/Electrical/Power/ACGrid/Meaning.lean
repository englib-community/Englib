/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.ACGrid
public import Englib.Electrical.Power.ACGrid

/-!
# Alternating current grid certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedACGrid.sum_active`.
-/

@[expose] public section

open Englib.Run Finset
open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Powers add up to the losses.** -/
theorem VerifiedACGrid.sum_active (V : VerifiedACGrid) :
    ∑ i, V.data.grid.active V.data.state i =
      ∑ j, V.data.grid.res j * V.data.grid.curSq V.data.state j :=
  V.data.grid.sum_active _ fun j => (V.ok.1.2.2.2 j).2

end Englib.Cert
