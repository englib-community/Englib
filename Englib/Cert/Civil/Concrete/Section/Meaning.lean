/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Concrete.Section
public import Englib.Civil.Concrete.Section

/-!
# Concrete section certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedConcreteSection.moment_le`.
* `Cert.VerifiedConcreteSection.steel_yields`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The section carries the moment, also with stronger concrete.** -/
theorem VerifiedConcreteSection.moment_le (V : VerifiedConcreteSection) {f : ℚ}
    (hf : V.data.stress ≤ f) :
    V.data.moment ≤ ({ V.data with stress := f } : Concrete.Section).capacity :=
  Concrete.Section.moment_le V.ok hf

end Englib.Cert

namespace Englib.Cert

/-- **The steel yields before the concrete fails.** -/
theorem VerifiedConcreteSection.steel_yields (V : VerifiedConcreteSection) :
    V.data.axis < V.data.depth ∧ V.data.yield ≤ V.data.modulus * V.data.steelStrain :=
  Concrete.Section.steel_yields V.ok

end Englib.Cert
