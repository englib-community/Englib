/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.Vipr
public import Englib.Core.Optimization.Vipr

/-!
# VIPR proofs: what a verified one means

The theorem about verified certificates that needs Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedVipr.sound`: no point is feasible, or the optimum lies within the claimed bounds.
-/

@[expose] public section

open Englib.Cert Englib.Vipr

namespace Englib.Cert

/-- The claim of a verified proof is true of the program in the file. -/
theorem VerifiedVipr.sound (W : VerifiedVipr) : W.data.problem.Means W.data.claim :=
  Problem.sound W.valid

end Englib.Cert
