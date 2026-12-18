/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FlowNetwork.Balance
public import Englib.Core.FlowNetwork.Balance

/-!
# Flow-network-balance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFlowBalance.balance`.
* `Cert.VerifiedFlowBalance.total`.
* `Cert.VerifiedFlowBalance.within`.
* `Cert.VerifiedFlowBalance.relief_path`.
* `Cert.VerifiedFlowBalance.relief_capacity`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

namespace VerifiedFlowBalance

variable (V : VerifiedFlowBalance)

/-- **Balance at every node**: flow out minus flow in equals what the node gives. -/
theorem balance (i : Fin V.N.n) : V.N.g.netOutflow V.N.q i = V.N.s i :=
  FlowBalance.Net.balance (V.N.flowOkQ_eq ▸ V.flows) i

/-- **Sources give exactly what sinks take.** -/
theorem total : ∑ i, V.N.s i = 0 := FlowBalance.Net.total (V.N.flowOkQ_eq ▸ V.flows)

/-- Every flow goes the drawn way, within its line's capacity. -/
theorem within (j : Fin V.N.g.numEdges) :
    0 ≤ V.N.q j ∧ ∀ c, V.N.cap j = some c → V.N.q j ≤ c :=
  FlowBalance.Net.within (V.N.flowOkQ_eq ▸ V.flows) j

/-- **Every vessel has a relief path** through lines with no isolation valve, in their drawn
direction. -/
theorem relief_path {v : Fin V.N.n} (hv : V.N.vessel v = true) :
    ∃ r d, V.N.relief r = true ∧ V.N.disposal d = true ∧ FlowBalance.Downstream V.N.open v r ∧
      FlowBalance.Downstream V.N.open r d :=
  FlowBalance.Net.relief_path (V.N.reliefOkQ_eq ▸ V.relief) hv

/-- **Enough relief capacity** for every vessel. -/
theorem relief_capacity {v : Fin V.N.n} (hv : V.N.vessel v = true) :
    V.N.load v ≤ V.N.available v :=
  FlowBalance.Net.relief_capacity (V.N.reliefOkQ_eq ▸ V.relief) hv

end VerifiedFlowBalance

end Englib.Cert
