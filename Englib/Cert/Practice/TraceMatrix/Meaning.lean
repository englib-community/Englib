/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.TraceMatrix
public import Englib.Practice.TraceMatrix

/-!
# Trace matrix certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTrace.link_adjacent`.
* `Cert.VerifiedTrace.down`.
* `Cert.VerifiedTrace.up`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every link joins neighbouring levels.** -/
theorem VerifiedTrace.link_adjacent (V : VerifiedTrace) {l : Fin V.n × Fin V.n}
    (hl : l ∈ V.data.links) : V.data.Adjacent l :=
  Trace.Matrix.link_adjacent (V.data.check_iff.1 V.ok) hl

/-- **An item that is not at the last level and not waived has a link down.** -/
theorem VerifiedTrace.down (V : VerifiedTrace) {p : Fin V.n}
    (hp : V.data.level p + 1 < V.data.levels) (hw : V.data.waived p = false) : V.data.HasDown p :=
  Trace.Matrix.down_of_not_last (V.data.check_iff.1 V.ok) hp hw

/-- **An item that is not at the first level and not derived has a link up.** -/
theorem VerifiedTrace.up (V : VerifiedTrace) {p : Fin V.n} (hp : 0 < V.data.level p)
    (hd : V.data.derived p = false) : V.data.HasUp p :=
  Trace.Matrix.up_of_not_first (V.data.check_iff.1 V.ok) hp hd

end Englib.Cert
