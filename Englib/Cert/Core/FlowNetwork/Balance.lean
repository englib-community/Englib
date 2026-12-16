/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.FlowNetwork.Balance

/-!
# Flow-network-balance certificates (JSON)

A `flow-network-balance` certificate lists the parts and lines of a P&ID or an HVAC duct
diagram, as exported from the drawing or model (never the drawing itself), with the design
flows. The checker proves that the flows balance at every node, that each flow goes the drawn
way within the line's capacity, and that every vessel has a relief path with enough capacity.

```json
{ "kind": "flow-network-balance", "unit": "kg/s",
  "nodes": [{"id": "P-101", "type": "source", "flow": {"num": 5, "den": 1}},
            {"id": "V-101", "type": "vessel", "reliefLoad": {"num": 6, "den": 1}},
            {"id": "PSV-101", "type": "relief", "capacity": {"num": 8, "den": 1}},
            {"id": "FL-1", "type": "disposal"},
            {"id": "T-201", "type": "sink", "flow": {"num": 5, "den": 1}}],
  "lines": [{"id": "L1", "from": "P-101", "to": "V-101", "flow": {"num": 5, "den": 1}},
            {"id": "L2", "from": "V-101", "to": "T-201", "flow": {"num": 5, "den": 1},
             "isolation": true},
            {"id": "L3", "from": "V-101", "to": "PSV-101", "flow": {"num": 0, "den": 1}},
            {"id": "L4", "from": "PSV-101", "to": "FL-1", "flow": {"num": 0, "den": 1}}] }
```

`type` is `source` or `sink` (with the flow it gives or takes, at least 0), `junction`,
`vessel` (with its relief load `reliefLoad`, optional), `relief` (a safety valve or bursting
disc, with its relieving capacity `capacity`) or `disposal` (a flare or a vent). A line goes
`from` → `to` in the direction of flow; `capacity` is optional; `isolation: true` marks a line
with a valve that can be closed (a valve locked or sealed open does not count).

## Main definitions

* `Cert.FlowBalanceLit`, `Cert.VerifiedFlowBalance`, `Cert.verifyFlowBalanceJson`.

## Main statements

* `Cert.VerifiedFlowBalance.balance`, `total`, `within`, `relief_path`, `relief_capacity`.

## Tags

certificate, JSON, P&ID, HVAC, mass balance, pressure relief
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A part of the diagram (untrusted). -/
structure FlowNodeLit where
  /-- Its tag on the diagram (`"V-101"`). -/
  id : String
  /-- `"source"`, `"sink"`, `"junction"`, `"vessel"`, `"relief"` or `"disposal"`. -/
  type : String
  /-- For a source or a sink: the flow it gives or takes (at least 0). -/
  flow : Option RatLit := none
  /-- For a vessel: its relief load, from the relief study. -/
  reliefLoad : Option RatLit := none
  /-- For a relief device: its relieving capacity. -/
  capacity : Option RatLit := none
  deriving FromJson, ToJson, Inhabited

/-- A line (untrusted). -/
structure FlowLineLit where
  /-- Its number on the diagram. -/
  id : String
  /-- Where the flow comes from. -/
  «from» : String
  /-- Where it goes. -/
  «to» : String
  /-- Design flow, from `from` to `to`. -/
  flow : RatLit
  /-- Largest flow the line can carry (optional). -/
  capacity : Option RatLit := none
  /-- The line has a valve that can be closed (false if left out). -/
  isolation : Option Bool := none
  deriving FromJson, ToJson, Inhabited

/-- Raw (untrusted) certificate. -/
structure FlowBalanceLit where
  /-- Must be `"flow-network-balance"`. -/
  kind : String
  /-- Unit of every flow (for the record only). -/
  unit : Option String := none
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The parts. -/
  nodes : Array FlowNodeLit
  /-- The lines. -/
  lines : Array FlowLineLit
  deriving FromJson, ToJson

/-- A checked certificate. -/
structure VerifiedFlowBalance where
  /-- The diagram. -/
  N : FlowBalance.Net
  /-- The name of each node. -/
  names : Array String
  /-- **Proof**: the flow checks. -/
  flows : N.flowOk = true
  /-- **Proof**: the relief check. -/
  relief : N.reliefOk = true

namespace VerifiedFlowBalance

variable (V : VerifiedFlowBalance)

/-- **Balance at every node**: flow out minus flow in equals what the node gives. -/
theorem balance (i : Fin V.N.n) : V.N.g.netOutflow V.N.q i = V.N.s i :=
  FlowBalance.Net.balance V.flows i

/-- **Sources give exactly what sinks take.** -/
theorem total : ∑ i, V.N.s i = 0 := FlowBalance.Net.total V.flows

/-- Every flow goes the drawn way, within its line's capacity. -/
theorem within (j : Fin V.N.g.numEdges) :
    0 ≤ V.N.q j ∧ ∀ c, V.N.cap j = some c → V.N.q j ≤ c :=
  FlowBalance.Net.within V.flows j

/-- **Every vessel has a relief path** through lines with no isolation valve, in their drawn
direction. -/
theorem relief_path {v : Fin V.N.n} (hv : V.N.vessel v = true) :
    ∃ r d, V.N.relief r = true ∧ V.N.disposal d = true ∧ FlowBalance.Downstream V.N.open v r ∧
      FlowBalance.Downstream V.N.open r d :=
  FlowBalance.Net.relief_path V.relief hv

/-- **Enough relief capacity** for every vessel. -/
theorem relief_capacity {v : Fin V.N.n} (hv : V.N.vessel v = true) :
    V.N.load v ≤ V.N.available v :=
  FlowBalance.Net.relief_capacity V.relief hv

end VerifiedFlowBalance

/-- The node types a flow diagram may use. -/
def flowNodeTypes : List String := ["source", "sink", "junction", "vessel", "relief", "disposal"]

/-- Validate a raw `flow-network-balance` certificate. -/
def verifyFlowBalance (c : FlowBalanceLit) : Except String VerifiedFlowBalance := do
  unless c.kind = "flow-network-balance" do
    throw s!"kind: expected \"flow-network-balance\", got \"{c.kind}\""
  let n := c.nodes.size
  let ids := c.nodes.map (·.id)
  let num (what : String) (r : Option RatLit) : Except String ℚ := do
    let some r := r | throw s!"{what}: missing"
    checkVector what #[r] 1
    unless decide (0 ≤ r.toRat) do throw s!"{what}: must be at least 0"
    pure r.toRat
  let mut give : Array ℚ := #[]
  let mut load : Array ℚ := #[]
  let mut cap : Array ℚ := #[]
  for v in c.nodes, i in [0:n] do
    if (ids.extract 0 i).contains v.id then throw s!"nodes: \"{v.id}\" is listed twice"
    unless flowNodeTypes.contains v.type do
      throw s!"node {v.id}: type must be one of {flowNodeTypes}, not \"{v.type}\""
    let gv ← if v.type = "source" then num s!"source {v.id}: flow" v.flow
      else if v.type = "sink" then (- ·) <$> num s!"sink {v.id}: flow" v.flow
      else pure 0
    let lv ← if v.type = "vessel" && v.reliefLoad.isSome then
        num s!"vessel {v.id}: reliefLoad" v.reliefLoad else pure 0
    let cv ← if v.type = "relief" then num s!"relief device {v.id}: capacity" v.capacity
      else pure 0
    give := give.push gv
    load := load.push lv
    cap := cap.push cv
  let edges ← c.lines.toList.mapM fun w => do
    checkVector s!"line {w.id}: flow" #[w.flow] 1
    if let some k := w.capacity then checkVector s!"line {w.id}: capacity" #[k] 1
    let some a := ids.idxOf? w.«from» | throw s!"line {w.id}: there is no node \"{w.«from»}\""
    let some b := ids.idxOf? w.«to» | throw s!"line {w.id}: there is no node \"{w.«to»}\""
    if h : a < n ∧ b < n then
      match Edge.mk? (⟨a, h.1⟩ : Fin n) ⟨b, h.2⟩ with
      | some e => pure e
      | none => throw s!"line {w.id}: both ends on the same node"
    else throw s!"line {w.id}: bad node"
  let line (j : ℕ) := c.lines[j]!
  let N : FlowBalance.Net :=
    { n := n, g := ⟨edges⟩, q := fun j => (line j).flow.toRat, s := fun i => give[i]!,
      cap := fun j => (line j).capacity.map (·.toRat),
      isolable := fun j => (line j).isolation.getD false,
      vessel := fun i => c.nodes[i]!.type == "vessel",
      relief := fun i => c.nodes[i]!.type == "relief",
      disposal := fun i => c.nodes[i]!.type == "disposal",
      load := fun i => load[i]!, capacity := fun i => cap[i]! }
  -- Flows, with messages.
  for j in List.finRange N.g.numEdges do
    let w := line j
    unless decide (0 ≤ N.q j) do
      throw s!"line {w.id}: the flow {showDec (N.q j) 4} is negative: it goes against the \
        drawn direction, from {w.«to»} to {w.«from»}. Draw the line the other way"
    if let some k := N.cap j then
      unless decide (N.q j ≤ k) do
        throw s!"line {w.id}: carries {showDec (N.q j) 4}, more than its capacity \
          {showDec k 4}"
  let outA := N.g.outflowArr N.q
  for i in List.finRange n do
    let out := outA[i.val]?.getD 0
    unless decide (out = N.s i) do
      let v := c.nodes[i]!
      let what := if v.type = "source" then
          s!"is a source of {showDec (N.s i) 4}, so it should be that"
        else if v.type = "sink" then s!"is a sink of {showDec (-N.s i) 4}, so it should be \
          {showDec (N.s i) 4}"
        else "is not a source or a sink, so it should be 0"
      throw s!"node {v.id}: not balanced. The flow out minus the flow in is {showDec out 4}, \
        but the node {what}"
  -- Relief, with messages.
  for v in List.finRange n do
    unless N.vessel v do continue
    unless (List.finRange n).any (N.serves v) do
      throw s!"vessel {c.nodes[v]!.id}: no relief path. Following the lines without an \
        isolation valve, in their drawn direction, from the vessel does not reach a relief \
        device that leads on to a flare or vent"
    unless decide (N.load v ≤ N.available v) do
      throw s!"vessel {c.nodes[v]!.id}: relief load {showDec (N.load v) 4}, but the relief \
        devices on its relief path can pass only {showDec (N.available v) 4}"
  if h : N.flowOk = true ∧ N.reliefOk = true then
    pure ⟨N, ids, h.1, h.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyFlowBalance` it. -/
def verifyFlowBalanceJson (s : String) : Except String VerifiedFlowBalance := do
  let j ← Json.parse s
  let c ← fromJson? (α := FlowBalanceLit) j
  verifyFlowBalance c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreFlowNetworkBalance

open Englib.Run Englib.Cert

/-- Checks `flow-network-balance` certificates. -/
def checkFlowNetworkBalance : KindCheck := .custom fun kind contents report => do
  match verifyFlowBalanceJson contents with
  | .ok V =>
    let evidence := ["the parts, lines and flows were read correctly from the diagram or \
        model (the extraction step)",
      "the flows come from a process or air-flow calculation (not checked here)",
      "the relief loads and capacities come from the relief study (not checked here)",
      "the relief path is checked as joined lines, not as a direction of flow"]
    let vessels := (List.finRange V.N.n).countP fun i => V.N.vessel i
    report true [("kind", kind), ("verdict", "balanced-relieved"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.N.n} parts, {V.N.g.numEdges} lines: balanced at every part, every flow " ++
        s!"within its line; {vessels} vessels, each with a relief path and enough relief " ++
        s!"capacity; evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "flow-network-balance", check := checkFlowNetworkBalance }]

end Englib.Cert.Kinds.CoreFlowNetworkBalance
