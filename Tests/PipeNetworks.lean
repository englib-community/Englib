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

/-! ### The pressure at the nodes -/

/-- The chain with elevations and more fields, given as JSON text. -/
def chainPressure (elevations limits : String) : Except String Cert.VerifiedPipeNetwork :=
  Cert.verifyPipeNetworkJson
    (((chainJson.dropEnd 1).copy ++ ",\"elevations\":" ++ elevations ++ "," ++ limits) ++ "}")

/-- The certificate is refused, with this text in the message. -/
def refusedWith (text : String) : Except String Cert.VerifiedPipeNetwork → Bool
  | .ok _ => false
  | .error e => (e.splitOn text).length > 1

-- heads 10, 6, 4; pressure heads 5 and 3 at the junctions
#guard (chainPressure "[10,1,1]" "\"minPressureHead\":3").toBool
#guard (chainPressure "[10,1,1]" "\"minPressureHead\":3,\"maxPressureHead\":5").toBool
#guard refusedWith "node 2: the pressure head is 3 (head 4 minus elevation 1), below the least \
  allowed 3.5: 0.5 is missing" (chainPressure "[10,1,1]" "\"minPressureHead\":3.5")
#guard refusedWith "node 1: the pressure head is 5 (head 6 minus elevation 1), above the largest \
  allowed 4: 1 too much" (chainPressure "[10,1,1]" "\"maxPressureHead\":4")
-- one limit for each node, or none; a list also speaks of the reservoir
#guard (chainPressure "[10,1,1]" "\"minPressureHead\":[null,4,null]").toBool
#guard refusedWith "node 0" (chainPressure "[10,1,1]" "\"minPressureHead\":[1,4,null]")
#guard refusedWith "no node has a limit"
  (chainPressure "[10,1,1]" "\"minPressureHead\":[null,null,null]")
#guard refusedWith "expected 3 entries" (chainPressure "[10,1,1]" "\"minPressureHead\":[4]")
#guard refusedWith "is above the largest"
  (chainPressure "[10,1,1]" "\"minPressureHead\":3,\"maxPressureHead\":2")
#guard refusedWith "expected 3 entries" (chainPressure "[1,1]" "\"minPressureHead\":3")
#guard refusedWith "zero denominator" (chainPressure "[10,1,1]" "\"minPressureHead\":\"3/0\"")
-- a limit without elevations, and elevations without a limit
#guard refusedWith "elevations: needed" (Cert.verifyPipeNetworkJson
  ((chainJson.dropEnd 1).copy ++ ",\"minPressureHead\":3}"))
#guard refusedWith "given without a limit" (Cert.verifyPipeNetworkJson
  ((chainJson.dropEnd 1).copy ++ ",\"elevations\":[10,1,1]}"))
-- a tolerance of 1/2 for 2 junctions leaves the heads uncertain by 1
#guard refusedWith "not proved: node 2" (Cert.verifyPipeNetworkJson
  ((chainJson.replace "\"tolerance\":{\"num\":0,\"den\":1}}" "\"tolerance\":0.5,") ++
    "\"elevations\":[10,1,1],\"minPressureHead\":2.5}"))
#guard (Cert.verifyPipeNetworkJson
  ((chainJson.replace "\"tolerance\":{\"num\":0,\"den\":1}}" "\"tolerance\":0.5,") ++
    "\"elevations\":[10,1,1],\"minPressureHead\":2}")).toBool

/-- What an accepted certificate with limits says: the one exact steady state keeps them. -/
example (V : Cert.VerifiedPipeNetwork) (P : Cert.ServicePressure V.state V.tol) :
    ∃ Q H, V.N.SteadyState V.law Q H ∧ P.limits.Holds H := by
  obtain ⟨Q, H, h, hP, _⟩ := V.service_pressure P
  exact ⟨Q, H, h, hP⟩

end Englib.Tests
