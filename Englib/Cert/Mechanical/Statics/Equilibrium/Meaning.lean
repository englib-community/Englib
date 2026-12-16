/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Statics.Equilibrium
public import Englib.Mechanical.Statics.Wrench

/-!
# Static-equilibrium certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEquilibrium.abs_momentAbout_le`.
-/

@[expose] public section

open Englib.Cert

namespace Englib.Cert

/-- Moment balance about any point, with the propagated tolerance. -/
theorem VerifiedEquilibrium.abs_momentAbout_le (V : VerifiedEquilibrium) (A : Fin 3 → ℚ)
    (k : Fin 3) : |momentAbout A V.ws k| ≤ V.τM + (|A 0| + |A 1| + |A 2|) * V.τF :=
  ((Wrench.balancedQ_iff _ _ _).mp V.balanced).abs_momentAbout_le A k

end Englib.Cert
