/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: power flow (DC and AC)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## DC power flow -/

/-- Three buses in a triangle, `b = 10` p.u. on every line, limit `1`; slack
bus 0, a load of `1` at bus 1 and a generator of `1/2` at bus 2. -/
def triGrid : DCGrid 3 ℚ where
  graph := ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩]⟩
  susceptance := ![10, 10, 10]
  susceptance_pos := by decide
  limit := ![1, 1, 1]
  slack := 0
  injection := ![0, -1, 1/2]

/-- Angles `0, −1/20, 0`: flows `1/2, −1/2, 0`. -/
def triFlow : triGrid.State := ⟨![0, -1/20, 0]⟩

theorem triFlow_valid : triFlow.Valid := by decide +kernel
theorem triFlow_secure : triFlow.WithinLimits := by decide +kernel

/-- The slack generator supplies the missing `1/2`. -/
example : triFlow.slackInjection = -∑ i ∈ Finset.univ.erase triGrid.slack, triGrid.injection i :=
  triFlow_valid.slack_balance

/-- Post-contingency angles for the outage of each line. -/
def triPost : Fin triGrid.graph.numEdges → triGrid.State :=
  fun k => ⟨[![0, -3/20, -1/20], ![0, -1/10, 1/20], ![0, -1/20, 0]].getD k.val ![0, 0, 0]⟩

/-- Kernel-checked N−1 security with emergency limits `2`. -/
theorem triGrid_n1 : triGrid.N1Secure triFlow triPost (fun _ => 2) := by decide +kernel

/-- Hence after losing line 0 the other lines carry at most `2`. -/
example : |(triPost ⟨0, by decide⟩).flow ⟨1, by decide⟩| ≤ 2 :=
  triGrid_n1.post_within_limits _ _ (by decide)

/-- Two generators of `1/2` p.u. at buses 0 and 2, equal participation, capacity `2`. -/
def triGens : Fin 2 → DCGrid.Generator 3 ℚ := ![⟨0, 1/2, 1, 2⟩, ⟨2, 1/2, 1, 2⟩]

/-- Angles after the outage of each generator (with redispatch). -/
def triGenPost : Fin 2 → triGrid.State := ![⟨![0, -1/30, 1/30]⟩, ⟨![0, -1/15, -1/30]⟩]

/-- Kernel-checked: every single generator outage is survived. -/
theorem triGrid_genSecure : triGrid.GenSecure triGens triGenPost (fun _ => 2) := by
  decide +kernel

/-- The lost output is exactly replaced. -/
example : ∑ i, DCGrid.redispatch triGens triGrid 0 i = ∑ i, triGrid.injection i :=
  DCGrid.sum_redispatch triGens triGrid 0 (by decide +kernel)

/-- The same flow as a JSON certificate. -/
def triFlowBody : String :=
  "{\"kind\":\"dc-power-flow\",\"lines\":[" ++
  "{\"u\":0,\"v\":1,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}," ++
  "{\"u\":1,\"v\":2,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}," ++
  "{\"u\":0,\"v\":2,\"susceptance\":{\"num\":10,\"den\":1},\"limit\":{\"num\":1,\"den\":1}}]," ++
  "\"slack\":0,\"injections\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":1}," ++
  "{\"num\":1,\"den\":2}],\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":20}," ++
  "{\"num\":0,\"den\":1}]"

/-- Closed JSON object. -/
def triFlowJson : String := triFlowBody ++ "}"

#guard (Cert.verifyDCPowerFlowJson triFlowJson).toBool
#guard Cert.certKind triFlowJson == .ok "dc-power-flow"
/-- With all three post-contingency states: N−1 secure. -/
def triFlowN1Json : String :=
  triFlowBody ++
  ",\"emergencyLimits\":[{\"num\":2,\"den\":1},{\"num\":2,\"den\":1},{\"num\":2,\"den\":1}]," ++
  "\"contingencies\":[" ++
  "{\"line\":0,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-3,\"den\":20" ++
  "},{\"num\":-1,\"den\":20}]}," ++
  "{\"line\":1,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":10" ++
  "},{\"num\":1,\"den\":20}]}," ++
  "{\"line\":2,\"angles\":[{\"num\":0,\"den\":1},{\"num\":-1,\"den\":20},{\"num\":0,\"den\":1}]}]}"

#guard (match Cert.verifyDCPowerFlowJson triFlowN1Json with | .ok V => V.n1 | .error _ => false)
-- Emergency limits of 1/2 are exceeded after the outage of line 0.
#guard (Cert.verifyDCPowerFlowJson (triFlowN1Json.replace
  "\"emergencyLimits\":[{\"num\":2,\"den\":1}" "\"emergencyLimits\":[{\"num\":1,\"den\":2}")
  matches .error _)
-- A limit of 1/4 on line 0 is exceeded by its flow 1/2.
#guard (Cert.verifyDCPowerFlowJson (triFlowJson.replace
  "\"limit\":{\"num\":1,\"den\":1}}," "\"limit\":{\"num\":1,\"den\":4}},")
  matches .error "lines[0]: flow 0.5 exceeds the limit 0.25 (100% too high)")

/-! ## AC power flow: one solution in the box -/

/-- A fraction in JSON. -/
def pfq (n d : Int) : String := s!"\{\"num\": {n}, \"den\": {d}}"

/-- Two buses joined by a line of reactance `1/10` p.u.: bus 0 is the slack (`1 + 0 j`), bus 1
takes `1/2` p.u. of active power; `half` is the half-width of the box of bus 1, in thousandths. -/
def twoBusCert (half : Int) : String :=
  let r (a b : Int × Int) : String := s!"[{pfq a.1 a.2}, {pfq b.1 b.2}]"
  "{\"kind\": \"ac-power-flow\", \"buses\": [" ++
  s!"\{\"type\": \"slack\", \"voltage\": \{\"re\": {pfq 1 1}, \"im\": {pfq 0 1}}, " ++
  s!"\"re\": {r (9999, 10000) (10001, 10000)}, \"im\": {r (-1, 10000) (1, 10000)}, " ++
  s!"\"guess\": {r (1, 1) (0, 1)}}, " ++
  s!"\{\"type\": \"pq\", \"active\": {r (-1, 2) (-1, 2)}, \"reactive\": {r (0, 1) (0, 1)}, " ++
  s!"\"re\": {r (9975 - 10 * half, 10000) (9975 + 10 * half, 10000)}, " ++
  s!"\"im\": {r (-50 - half, 1000) (-50 + half, 1000)}, " ++
  s!"\"guess\": {r (9975, 10000) (-1, 20)}}], " ++
  s!"\"lines\": [\{\"u\": 0, \"v\": 1, \"r\": {pfq 0 1}, \"x\": {pfq 1 10}}], " ++
  s!"\"inverse\": [[{pfq 1 1}, {pfq 0 1}, {pfq 0 1}, {pfq 0 1}], " ++
  s!"[{pfq 1008 1000}, {pfq 1 100}, {pfq 1 20}, {pfq 1 10}], " ++
  s!"[{pfq 0 1}, {pfq 0 1}, {pfq 1 1}, {pfq 0 1}], " ++
  s!"[{pfq 1 20}, {pfq 1 10}, {pfq 997 1000}, {pfq 0 1}]]}"

/- A box of half-width 1/1000 around the guess: accepted. -/
#guard (Cert.verifyPowerFlowJson (twoBusCert 1)).toBool

/- A box of no width: refused. -/
#guard !(Cert.verifyPowerFlowJson (twoBusCert 0)).toBool

end Englib.Tests
