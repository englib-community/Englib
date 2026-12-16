/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Power.CircuitTopology
public import Mathlib.Analysis.Complex.Basic

/-!
# Circuit-topology certificates (JSON)

A `circuit-topology` certificate lists the parts and cables of an electrical one-line diagram or
wiring diagram, as exported from the drawing or model (never the drawing itself). The checker
proves that every load is fed, that every load is behind a protective device, that there is no
unintended loop, and that no cable or device carries more than its rating.

```json
{ "kind": "circuit-topology",
  "nodes": [{"id": "T1", "type": "source"},
            {"id": "Q1", "type": "device", "rating": {"num": 100, "den": 1}},
            {"id": "M1", "type": "load", "current": {"num": 30, "den": 1}}],
  "cables": [{"id": "W1", "from": "T1", "to": "Q1", "rating": {"num": 125, "den": 1}},
             {"id": "W2", "from": "Q1", "to": "M1", "rating": {"num": 100, "den": 1}}] }
```

`type` is `source`, `bus`, `device` (a breaker or fuse, with its rated current `rating`) or
`load` (with its design current `current`). A cable has its current rating `rating` (A). A
cable marked `"open": true` (a normally open tie) is left out.

## Main definitions

* `Cert.TopoLit`, `Cert.VerifiedTopo`, `Cert.verifyTopoJson`.

## Main statements

* `Cert.VerifiedTopo.within_ratings`: every cable and device within its rating, for any AC
  currents that obey Kirchhoff's law.
* `Cert.VerifiedTopo.fed`, `Cert.VerifiedTopo.protection`.

## Tags

certificate, JSON, one-line diagram, protection, radial network
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A part of the diagram (untrusted). -/
structure TopoNodeLit where
  /-- Its name on the diagram (`"Q3"`). -/
  id : String
  /-- `"source"`, `"bus"`, `"device"` or `"load"`. -/
  type : String
  /-- For a device: its rated current (A). -/
  rating : Option RatLit := none
  /-- For a load: its design current (A). -/
  current : Option RatLit := none
  deriving FromJson, ToJson, Inhabited

/-- A cable (untrusted). -/
structure TopoCableLit where
  /-- Its name on the diagram. -/
  id : String
  /-- One end. -/
  «from» : String
  /-- The other end. -/
  «to» : String
  /-- Its current rating (A). -/
  rating : RatLit
  /-- A normally open tie: left out of the network (false if left out). -/
  «open» : Option Bool := none
  deriving FromJson, ToJson, Inhabited

/-- Raw (untrusted) certificate. -/
structure TopoLit where
  /-- Must be `"circuit-topology"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The parts. -/
  nodes : Array TopoNodeLit
  /-- The cables. -/
  cables : Array TopoCableLit
  deriving FromJson, ToJson

/-- A checked certificate. The parts are numbered from the sources outwards; `names` gives each
number's name, and `cableNames` the name of the cable that feeds each part. -/
structure VerifiedTopo where
  /-- The network. -/
  N : Topo.Net
  /-- The name of each part. -/
  names : Array String
  /-- The name of the cable that feeds each part. -/
  cableNames : Array String
  /-- **Proof**: no loop. -/
  radial : N.radialOk = true
  /-- **Proof**: the rating checks. -/
  ratings : N.ratingOk = true
  /-- **Proof**: the graph checks. -/
  graph : N.graphOk = true

namespace VerifiedTopo

variable (V : VerifiedTopo)

/-- **Every cable and device within its rating**: for AC currents (complex amperes) that obey
Kirchhoff's law at every part, with each part drawing at most its design current, the cable that
feeds each part carries at most its rating; a protective device carries at most its rated
current; and the nearest device upstream of each cable is rated no higher than the cable. -/
theorem within_ratings {load I : ℕ → ℂ} (hI : V.N.KCL load I)
    (hL : ∀ k < V.N.n, ‖load k‖ ≤ V.N.L k) {k : ℕ} (hk : k < V.N.n)
    (hs : V.N.src k = false) :
    ‖I k‖ ≤ V.N.rating k ∧ (V.N.dev k = true → ‖I k‖ ≤ V.N.devRating k) ∧
      ∀ d, V.N.guard k = some d → (V.N.devRating d : ℝ) ≤ V.N.rating k :=
  Topo.Net.within_ratings V.ratings hI hL hk hs

/-- **Every load is fed** from some source by a chain of cables. -/
theorem fed {l : Fin V.N.n} (hl : V.N.isLoad l = true) :
    ∃ s : Fin V.N.n, V.N.src s = true ∧ (V.N.graph fun _ => true).Reach s l :=
  Topo.Net.fed V.graph hl

/-- **Every load is protected**: with the cables that touch a protective device cut, no load is
joined to any source. -/
theorem protection {l s : Fin V.N.n} (hl : V.N.isLoad l = true) (hs : V.N.src s = true) :
    ¬ V.N.cut.Reach s l :=
  Topo.Net.protection V.graph hl hs

end VerifiedTopo

/-- Validate a raw `circuit-topology` certificate. -/
def verifyTopo (c : TopoLit) : Except String VerifiedTopo := do
  unless c.kind = "circuit-topology" do
    throw s!"kind: expected \"circuit-topology\", got \"{c.kind}\""
  let n := c.nodes.size
  let ids := c.nodes.map (·.id)
  for v in c.nodes, i in [0:n] do
    if (ids.extract 0 i).contains v.id then throw s!"nodes: \"{v.id}\" is listed twice"
    unless ["source", "bus", "device", "load"].contains v.type do
      throw s!"node {v.id}: type must be source, bus, device or load, not \"{v.type}\""
    if v.type = "device" then
      let some r := v.rating | throw s!"device {v.id}: needs its rated current (rating)"
      checkVector s!"device {v.id}: rating" #[r] 1
    if v.type = "load" then
      let some r := v.current | throw s!"load {v.id}: needs its design current (current)"
      checkVector s!"load {v.id}: current" #[r] 1
      unless decide (0 ≤ r.toRat) do throw s!"load {v.id}: the current must be at least 0"
  let idx (what nm : String) : Except String ℕ :=
    match ids.idxOf? nm with
    | some i => pure i
    | none => throw s!"{what}: there is no node \"{nm}\""
  let closed := c.cables.filter fun w => !(w.«open».getD false)
  let ends ← closed.mapM fun w => do
    checkVector s!"cable {w.id}: rating" #[w.rating] 1
    let a ← idx s!"cable {w.id}" w.«from»
    let b ← idx s!"cable {w.id}" w.«to»
    if a = b then throw s!"cable {w.id}: both ends on the same node"
    pure (a, b)
  -- Feed the nodes from the sources, one cable at a time.
  let srcs := (List.range n).filter fun i => c.nodes[i]!.type = "source"
  if srcs.isEmpty then throw "nodes: no source"
  let mut fedBy : Array (Option ℕ) := Array.replicate n none
  let mut order : Array ℕ := #[]
  for s in srcs do
    fedBy := fedBy.set! s (some closed.size)
    order := order.push s
  let mut parentOf : Array ℕ := Array.replicate n 0
  let mut used : Array Bool := Array.replicate closed.size false
  let mut head := 0
  while head < order.size do
    let k := order[head]!
    head := head + 1
    for j in [0:closed.size] do
      if used[j]! then continue
      let (a, b) := ends[j]!
      if a ≠ k && b ≠ k then continue
      let other := if a = k then b else a
      if fedBy[other]!.isSome then
        let w := closed[j]!
        throw s!"cable {w.id}: closes a loop. \"{w.«from»}\" and \"{w.«to»}\" are both fed \
          already, so the current could go round. If it is a normally open tie, mark it \
          \"open\": true"
      if c.nodes[other]!.type = "source" then
        throw s!"cable {closed[j]!.id}: joins two sources"
      fedBy := fedBy.set! other (some j)
      parentOf := parentOf.set! other k
      order := order.push other
      used := used.set! j true
  for v in c.nodes, i in [0:n] do
    if fedBy[i]!.isNone then
      throw s!"node {v.id}: not fed. No chain of closed cables joins it to a source"
  -- Renumber: node `order[k]` becomes `k`.
  let mut num : Array ℕ := Array.replicate n 0
  for k in [0:n] do num := num.set! order[k]! k
  let node (k : ℕ) := c.nodes[order[k]!]!
  let cableOf (k : ℕ) : Option TopoCableLit :=
    match fedBy[order[k]!]! with
    | some j => closed[j]?
    | none => none
  let N : Topo.Net :=
    { n := n, par := fun k => num[parentOf[order[k]!]!]!,
      src := fun k => (node k).type == "source", dev := fun k => (node k).type == "device",
      isLoad := fun k => (node k).type == "load",
      L := fun k => ((node k).current.getD ⟨0, 1⟩).toRat,
      rating := fun k => ((cableOf k).map (·.rating.toRat)).getD 0,
      devRating := fun k => ((node k).rating.getD ⟨0, 1⟩).toRat }
  let names := (Array.range n).map fun k => (node k).id
  let cableNames := (Array.range n).map fun k => ((cableOf k).map (·.id)).getD ""
  -- Ratings, with messages.
  for k in [0:n] do
    if N.src k then continue
    let f := N.flow k
    unless decide (f ≤ N.rating k) do
      throw s!"cable {cableNames[k]!}: overloaded. It feeds {names[k]!} and the loads beyond, \
        up to {showDec f 3} A, but is rated {showDec (N.rating k) 3} A"
    if N.dev k then
      unless decide (f ≤ N.devRating k) do
        throw s!"device {names[k]!}: rated {showDec (N.devRating k) 3} A, but the loads it \
          feeds draw up to {showDec f 3} A"
    if let some d := N.guard k then
      unless decide (N.devRating d ≤ N.rating k) do
        throw s!"cable {cableNames[k]!}: not protected against overload. It is rated \
          {showDec (N.rating k) 3} A, but the nearest device upstream, {names[d]!}, is rated \
          {showDec (N.devRating d) 3} A"
  -- Protection, with messages.
  let cut := N.cut
  for l in List.finRange n do
    unless N.isLoad l do continue
    for s in List.finRange n do
      if N.src s && cut.reachClosure s l then
        throw s!"load {names[l]!}: not protected. It can be reached from the source \
          {names[s]!} without passing through a protective device"
  if h : N.radialOk = true ∧ N.ratingOk = true ∧ N.graphOk = true then
    pure ⟨N, names, cableNames, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyTopo` it. -/
def verifyTopoJson (s : String) : Except String VerifiedTopo := do
  let j ← Json.parse s
  let c ← fromJson? (α := TopoLit) j
  verifyTopo c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalPowerCircuitTopology

open Englib.Run Englib.Cert

/-- Checks `circuit-topology` certificates. -/
def checkCircuitTopology : KindCheck := .custom fun kind contents report => do
  match verifyTopoJson contents with
  | .ok V =>
    let evidence := ["the parts and cables were read correctly from the diagram or model \
        (the extraction step)",
      "the design currents of the loads, and the ratings of the cables and devices (for \
        the way each cable is laid)",
      "the devices trip fast enough on overload and short circuit (not checked here)",
      "loops that are meant to be there (ring mains) are not covered"]
    report true [("kind", kind), ("verdict", "fed-protected-within-rating"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.N.n} parts: every load fed and behind a protective device, no loop, " ++
        s!"every cable and device within its rating; evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "circuit-topology", check := checkCircuitTopology }]

end Englib.Cert.Kinds.ElectricalPowerCircuitTopology
