/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Assembly
public import Englib.Practice.Assembly

/-!
# Assembly certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAssembly.before`.
* `Cert.VerifiedAssembly.removal_exact`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every part goes in before the parts in its way.** -/
theorem VerifiedAssembly.before (V : VerifiedAssembly) {a b : Fin V.n}
    (hab : (a, b) ∈ V.P.blocks.toList) : V.pos a < V.pos b := V.ok.before hab

/-- **For each part to reach, the list is exactly the parts that must come off.** -/
theorem VerifiedAssembly.removal_exact (V : VerifiedAssembly) (r : Removal V.n V.P)
    (i : Fin V.n) : r.S i = true ↔ V.P.MustGo r.t i :=
  ⟨fun h => Assembly.Plan.found_mustGo (V.P.found_of_foundB r.found) (r.rank i) i le_rfl h,
    Assembly.Plan.mustGo_mem r.closed⟩

end Englib.Cert
