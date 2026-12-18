/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.ModelReferences
public import Englib.Building.ModelReferences

/-!
# Model-references certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.storey_ok`.
* `Cert.host_ok`.
* `Cert.support_ok`.
* `Cert.grounded`.
* `Cert.support_touches`.
* `Cert.host_touches`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert.VerifiedModelRefs


variable (V : VerifiedModelRefs)

/-- **A storey reference points to a storey.** -/
theorem storey_ok {k s : ℕ} (hk : k < V.M.n) (hs : V.M.storey k = some s) :
    s < V.M.n ∧ V.M.isStorey s = true :=
  ModelRefs.Model.storey_ok V.refs hk hs

end Englib.Cert.VerifiedModelRefs

namespace Englib.Cert.VerifiedModelRefs


variable (V : VerifiedModelRefs)

/-- **A host exists, can host, and is on the same storey.** -/
theorem host_ok {k j : ℕ} (hk : k < V.M.n) (hj : V.M.host k = some j) :
    j < V.M.n ∧ V.M.canHost j = true ∧ V.M.storey j = V.M.storey k :=
  ModelRefs.Model.host_ok V.refs hk hj

end Englib.Cert.VerifiedModelRefs

namespace Englib.Cert.VerifiedModelRefs


variable (V : VerifiedModelRefs)

/-- **Only structural elements support others.** -/
theorem support_ok {k j : ℕ} (hk : k < V.M.n) (hj : j ∈ V.M.sup k) :
    j < V.M.n ∧ V.M.struct j = true :=
  ModelRefs.Model.support_ok V.refs hk hj

end Englib.Cert.VerifiedModelRefs

namespace Englib.Cert.VerifiedModelRefs


variable (V : VerifiedModelRefs)

/-- **Every structural element has a load path to a foundation.** -/
theorem grounded {k : ℕ} (hk : k < V.M.n) (hs : V.M.struct k = true) : V.M.Grounded k :=
  ModelRefs.Model.grounded V.paths hk hs

end Englib.Cert.VerifiedModelRefs

namespace Englib.Cert.VerifiedModelRefs


variable (V : VerifiedModelRefs)

/-- **Every support touches what it carries**, when both have boxes. -/
theorem support_touches {k j : ℕ} (hk : k < V.M.n) (hj : j ∈ V.M.sup k)
    {x y : Clash.Box ℚ} (hx : V.M.box k = some x) (hy : V.M.box j = some y) :
    ∃ p, Clash.Mem p x ∧ Clash.Mem p y :=
  ModelRefs.Model.support_touches V.place V.refs hk hj hx hy

end Englib.Cert.VerifiedModelRefs

namespace Englib.Cert.VerifiedModelRefs


variable (V : VerifiedModelRefs)

/-- **Every hosted element touches its host**, when both have boxes. -/
theorem host_touches {k j : ℕ} (hk : k < V.M.n) (hj : V.M.host k = some j)
    {x y : Clash.Box ℚ} (hx : V.M.box k = some x) (hy : V.M.box j = some y) :
    ∃ p, Clash.Mem p x ∧ Clash.Mem p y :=
  ModelRefs.Model.host_touches V.place V.refs hk hj hx hy

end Englib.Cert.VerifiedModelRefs
