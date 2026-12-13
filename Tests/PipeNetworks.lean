/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Water distribution networks

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Water distribution networks -/

/-- Reservoir 0 (head 10) feeding junctions 1 and 2 in series. -/
def chainNet : PipeNetwork 3 ℚ where
  graph := ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩]⟩
  resistance := ![100, 200]
  resistance_pos := by decide
  reservoir := ![true, false, false]
  reservoirHead := ![10, 0, 0]
  demand := ![0, 1/10, 1/10]

/-- Flows `1/5`, `1/10`; heads `10, 6, 4` (`10 − 100·(1/5)² = 6`). -/
def chainState : chainNet.State := ⟨![1/5, 1/10], ![10, 6, 4]⟩

/-- Kernel-checked: an exact steady state (tolerance `0`). -/
theorem chainState_valid : chainState.Valid 0 := by decide +kernel

/-- Hence the reservoir supplies exactly the total demand. -/
example : ∑ i, chainState.supply i = ∑ i, chainNet.demand i := chainState_valid.total_supply

/-- And the pipes dissipate energy. -/
example : 0 ≤ ∑ i, chainState.head i * (chainState.supply i - chainNet.demand i) :=
  chainState_valid.power_nonneg

/-- The same network as a JSON certificate. -/
def chainJson : String :=
  "{\"kind\":\"pipe-network\",\"pipes\":[{\"u\":0,\"v\":1,\"resistance\":{\"num\":100," ++
  "\"den\":1}},{\"u\":1,\"v\":2,\"resistance\":{\"num\":200,\"den\":1}}]," ++
  "\"reservoirs\":[{\"node\":0,\"head\":{\"num\":10,\"den\":1}}]," ++
  "\"demands\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":10},{\"num\":1,\"den\":10}]," ++
  "\"flows\":[{\"num\":1,\"den\":5},{\"num\":1,\"den\":10}]," ++
  "\"heads\":[{\"num\":10,\"den\":1},{\"num\":6,\"den\":1},{\"num\":4,\"den\":1}]," ++
  "\"tolerance\":{\"num\":0,\"den\":1}}"

#guard (Cert.verifyPipeNetworkJson chainJson).toBool
#guard Cert.certKind chainJson == .ok "pipe-network"
-- A wrong head at junction 2 violates the energy equation of pipe 1.
#guard !(Cert.verifyPipeNetworkJson (chainJson.replace "{\"num\":4,\"den\":1}"
  "{\"num\":5,\"den\":1}")).toBool
-- A flow that breaks continuity at junction 1 is rejected.
#guard !(Cert.verifyPipeNetworkJson (chainJson.replace "{\"num\":1,\"den\":5}"
  "{\"num\":1,\"den\":4}")).toBool

end Englib.Tests
