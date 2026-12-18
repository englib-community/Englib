/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Logic
public import Englib.Electronics.Logic

/-!
# Logic certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLogic.same`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The circuits give the same outputs for all inputs.** -/
theorem VerifiedLogic.same (V : VerifiedLogic) (x : Fin V.data.inputs → Bool) :
    V.data.left.eval x = V.data.right.eval x := Logic.Pair.same (Logic.Pair.checkB_iff.1 V.ok) x

end Englib.Cert
