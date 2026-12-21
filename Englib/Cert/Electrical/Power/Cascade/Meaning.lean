/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.Cascade
public import Englib.Electrical.Power.Cascade

/-!
# Cascading outages of a power grid: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedGridCascade.cascade`, `Cert.VerifiedGridCascade.stable`.
* `Cert.VerifiedGridCascade.flow_unique`.
-/

@[expose] public section

open Englib.DCGrid

namespace Englib.Cert.VerifiedGridCascade

variable (V : VerifiedGridCascade)

/-- **The stages are a cascade from the lines lost that stops**: each a power flow with its
lines out and its injections (only reduced), the slack within its range, each next stage with
the lines that went over their limit, and at most `maxShed` of load shed at the end. -/
theorem cascade : Cascade V.grid V.init V.smin V.smax V.maxShed V.stages :=
  cascade_of_cascadeBQ V.ok

/-- In the last stage, every line in service is within its limit. -/
theorem stable : ∃ l ∈ V.stages.getLast?, ∀ j, l.out j = false →
    |l.S.flowOut l.out j| ≤ V.grid.limit j :=
  V.cascade.stable

/-- **The trips do not depend on the solver**: any other angles that solve a stage's power flow
give the same flow on every line in service, so the same lines trip. -/
theorem flow_unique {t : Stage V.grid} (ht : t ∈ V.stages) {S' : V.grid.State}
    (h' : S'.ValidOut t.out t.P) (j : Fin V.grid.graph.numEdges) (hj : t.out j = false) :
    S'.flow j = t.S.flow j :=
  (State.ValidOut.flow_unique h' (V.cascade.valid t ht) j hj)

end Englib.Cert.VerifiedGridCascade
