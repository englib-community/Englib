/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Building.ModelReferences

/-!
# Model-references certificates (JSON)

A `model-references` certificate lists the elements of a building model and the references
between them, as exported from the model (an IFC file, a table; never the drawing itself). The
checker proves that the references hold together and that every structural element has a load
path to a foundation.

```json
{ "kind": "model-references", "hostTypes": ["wall", "slab"],
  "elements": [{"id": "L0", "type": "storey"},
               {"id": "F1", "type": "footing", "storey": "L0", "structural": true,
                "foundation": true},
               {"id": "C1", "type": "column", "storey": "L0", "structural": true,
                "supportedBy": ["F1"]},
               {"id": "W1", "type": "wall", "storey": "L0"},
               {"id": "D1", "type": "door", "storey": "L0", "host": "W1"}] }
```

An element of type `storey` is a storey. `storey`: the storey the element is on. `host`: the
element that hosts it (a door's wall), whose type must be in `hostTypes` (any type but
`storey` when left out) and on the same storey. `structural`: load-bearing. `foundation`: a
foundation (it must be structural). `supportedBy`: the structural elements that carry it.

## Main definitions

* `Cert.ModelRefsLit`, `Cert.VerifiedModelRefs`, `Cert.verifyModelRefsJson`.

## Main statements

* `Cert.VerifiedModelRefs.storey_ok`, `host_ok`, `support_ok`, `grounded`.

## Tags

certificate, JSON, BIM, IFC, references, load path
-/

open Lean

namespace Englib.Cert

/-- An element of the model (untrusted). -/
structure ModelElementLit where
  /-- Its identifier in the model (a tag, or an IFC GlobalId). -/
  id : String
  /-- Its type (`"storey"`, `"column"`, `"door"`, …). -/
  type : String
  /-- The storey it is on. -/
  storey : Option String := none
  /-- The element that hosts it. -/
  host : Option String := none
  /-- Load-bearing (false if left out). -/
  structural : Option Bool := none
  /-- A foundation (false if left out). -/
  foundation : Option Bool := none
  /-- The structural elements that carry it (none if left out). -/
  supportedBy : Option (Array String) := none
  deriving FromJson, ToJson, Inhabited

/-- Raw (untrusted) certificate. -/
structure ModelRefsLit where
  /-- Must be `"model-references"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The types that can host other elements (any type but `storey` if left out). -/
  hostTypes : Option (Array String) := none
  /-- The elements. -/
  elements : Array ModelElementLit
  deriving FromJson, ToJson

/-- A checked certificate. -/
structure VerifiedModelRefs where
  /-- The model, numbered. -/
  M : ModelRefs.Model
  /-- The identifier of each element. -/
  names : Array String
  /-- **Proof**: the references hold together. -/
  refs : M.refsOk = true
  /-- **Proof**: the load paths. -/
  paths : M.loadPathOk = true

namespace VerifiedModelRefs

variable (V : VerifiedModelRefs)

/-- **A storey reference points to a storey.** -/
theorem storey_ok {k s : ℕ} (hk : k < V.M.n) (hs : V.M.storey k = some s) :
    s < V.M.n ∧ V.M.isStorey s = true :=
  ModelRefs.Model.storey_ok V.refs hk hs

/-- **A host exists, can host, and is on the same storey.** -/
theorem host_ok {k j : ℕ} (hk : k < V.M.n) (hj : V.M.host k = some j) :
    j < V.M.n ∧ V.M.canHost j = true ∧ V.M.storey j = V.M.storey k :=
  ModelRefs.Model.host_ok V.refs hk hj

/-- **Only structural elements support others.** -/
theorem support_ok {k j : ℕ} (hk : k < V.M.n) (hj : j ∈ V.M.sup k) :
    j < V.M.n ∧ V.M.struct j = true :=
  ModelRefs.Model.support_ok V.refs hk hj

/-- **Every structural element has a load path to a foundation.** -/
theorem grounded {k : ℕ} (hk : k < V.M.n) (hs : V.M.struct k = true) : V.M.Grounded k :=
  ModelRefs.Model.grounded V.paths hk hs

end VerifiedModelRefs

/-- Validate a raw `model-references` certificate. -/
def verifyModelRefs (c : ModelRefsLit) : Except String VerifiedModelRefs := do
  unless c.kind = "model-references" do
    throw s!"kind: expected \"model-references\", got \"{c.kind}\""
  let es := c.elements
  let n := es.size
  let ids := es.map (·.id)
  for e in es, i in [0:n] do
    if (ids.extract 0 i).contains e.id then throw s!"elements: \"{e.id}\" is listed twice"
  let find (what nm : String) : Except String ModelElementLit :=
    match es.find? (·.id = nm) with
    | some e => pure e
    | none => throw s!"{what}: refers to \"{nm}\", which is not in the model"
  let canHost (e : ModelElementLit) : Bool :=
    match c.hostTypes with
    | some ts => ts.contains e.type
    | none => e.type != "storey"
  let isStruct (e : ModelElementLit) := e.structural.getD false
  let isFound (e : ModelElementLit) := e.foundation.getD false
  -- References, with messages.
  for e in es do
    if let some s := e.storey then
      let t ← find s!"{e.id}: storey" s
      unless t.type = "storey" do
        throw s!"{e.id}: its storey \"{s}\" is a {t.type}, not a storey"
    if let some h := e.host then
      let t ← find s!"{e.id}: host" h
      unless canHost t do throw s!"{e.id}: its host {h} is a {t.type}, which cannot host"
      unless t.storey = e.storey do
        throw s!"{e.id}: on storey {e.storey.getD "(none)"}, but its host {h} is on storey \
          {t.storey.getD "(none)"}"
    for j in e.supportedBy.getD #[] do
      let t ← find s!"{e.id}: supportedBy" j
      unless isStruct t do throw s!"{e.id}: supported by {j}, which is not structural"
    if isFound e && !isStruct e then
      throw s!"{e.id}: a foundation must be structural"
  -- Order: foundations, then structural elements carried by those already placed, then the rest.
  let mut order : Array ℕ := (Array.range n).filter fun i => isFound es[i]!
  let mut placed : Array String := order.map fun i => ids[i]!
  let mut left : List ℕ := (List.range n).filter fun i => isStruct es[i]! && !isFound es[i]!
  while !left.isEmpty do
    let ready := left.filter fun k => (es[k]!.supportedBy.getD #[]).any placed.contains
    if ready.isEmpty then
      let names := left.map fun k => ids[k]!
      throw s!"no load path to a foundation for {names}: following \"supportedBy\" from them \
        never reaches a foundation"
    for k in ready do
      order := order.push k
      placed := placed.push ids[k]!
    left := left.filter fun k => !ready.contains k
  order := order ++ (Array.range n).filter fun i => !isStruct es[i]!
  let mut num : Array ℕ := Array.replicate n 0
  for k in [0:n] do num := num.set! order[k]! k
  let idx (nm : String) : ℕ := (ids.idxOf? nm).map (num[·]!) |>.getD n
  let el (k : ℕ) := es[order[k]!]!
  let M : ModelRefs.Model :=
    { n := n, isStorey := fun k => (el k).type == "storey", canHost := fun k => canHost (el k),
      storey := fun k => (el k).storey.map idx, host := fun k => (el k).host.map idx,
      struct := fun k => isStruct (el k), found := fun k => isFound (el k),
      sup := fun k => ((el k).supportedBy.getD #[]).toList.map idx }
  if h : M.refsOk = true ∧ M.loadPathOk = true then
    pure ⟨M, (Array.range n).map fun k => (el k).id, h.1, h.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyModelRefs` it. -/
def verifyModelRefsJson (s : String) : Except String VerifiedModelRefs := do
  let j ← Json.parse s
  let c ← fromJson? (α := ModelRefsLit) j
  verifyModelRefs c

end Englib.Cert
