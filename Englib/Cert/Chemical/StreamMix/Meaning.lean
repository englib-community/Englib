/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.StreamMix
public import Englib.Chemical.Mixing
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-stream mixing certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStreamMix.mix_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The mix is at most the concentration claimed.** -/
theorem VerifiedStreamMix.mix_le (V : VerifiedStreamMix) :
    Mixing.mix ![V.m1, V.m2] ![V.c1, V.c2] ≤ V.cmax := by
  have h := V.ok.2.2.2
  simpa [Mixing.mix, Fin.sum_univ_two] using h

end Englib.Cert
