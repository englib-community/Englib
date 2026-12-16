/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.Assembly
public import Std.Data.HashMap

/-!
# Assembly certificates (JSON)

An `assembly` certificate lists the parts and which part is in the way of which. Englib finds
an assembly order (or checks the one given) and, for each part to reach in maintenance, the
parts that must come off first.

```json
{ "kind": "assembly", "parts": ["frame", "pump", "cover"],
  "inTheWay": [ { "part": "pump", "blocker": "cover" } ],
  "order": ["frame", "pump", "cover"], "reach": ["pump"] }
```

`order` (optional): the order you plan; without it Englib finds one. `reach` (optional): parts
to reach for maintenance.

## Main definitions

* `Cert.AssemblyLit`, `Cert.VerifiedAssembly`, `Cert.verifyAssemblyJson`.

## Main statements

* `Cert.VerifiedAssembly.before`: every part goes in before the parts in its way.
* `Cert.VerifiedAssembly.removal_exact`: for each part to reach, the list of parts to take off
  is exactly those that must come off.

## Tags

certificate, JSON, assembly order, maintenance, disassembly
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One link (raw): `blocker` is in the way of `part`. -/
structure InTheWayLit where
  /-- The part that is covered. -/
  part : String
  /-- The part in its way. -/
  blocker : String
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure AssemblyLit where
  /-- Must be `"assembly"`. -/
  kind : String
  /-- The parts' names. -/
  parts : Array String
  /-- Which part is in the way of which. -/
  inTheWay : Array InTheWayLit
  /-- The planned assembly order, if any. -/
  order : Option (Array String) := none
  /-- Parts to reach for maintenance. -/
  reach : Option (Array String) := none
  deriving FromJson, ToJson, Repr

/-- What must come off to reach one part, with its proofs. -/
structure Removal (n : ℕ) (P : Assembly.Plan n) where
  /-- The part to reach. -/
  t : Fin n
  /-- The parts that must come off (and the target). -/
  S : Fin n → Bool
  /-- Order of discovery. -/
  rank : Fin n → ℕ
  /-- The link that brought each part in. -/
  edge : Fin n → ℕ
  /-- **Proof**: the list frees the target. -/
  closed : P.Closed S t
  /-- **Proof**: every part of the list must come off. -/
  found : P.Found S t rank edge
  /-- The same flags as an array (for the report). -/
  flags : Array Bool

/-- A verified assembly certificate. -/
structure VerifiedAssembly where
  /-- Number of parts. -/
  n : ℕ
  /-- The links. -/
  P : Assembly.Plan n
  /-- The step of each part. -/
  pos : Fin n → Fin n
  /-- The part at each step. -/
  ord : Fin n → Fin n
  /-- **Proof** that the order is right. -/
  ok : P.OrderOk pos ord
  /-- What must come off, for each part to reach. -/
  removals : List (Removal n P)
  /-- The parts' names. -/
  names : Array String
  /-- Whether the order was given or found. -/
  given : Bool
  /-- The steps in order, as part numbers (for the report). -/
  steps : Array ℕ

/-- **Every part goes in before the parts in its way.** -/
theorem VerifiedAssembly.before (V : VerifiedAssembly) {a b : Fin V.n}
    (hab : (a, b) ∈ V.P.blocks.toList) : V.pos a < V.pos b := V.ok.before hab

/-- **For each part to reach, the list is exactly the parts that must come off.** -/
theorem VerifiedAssembly.removal_exact (V : VerifiedAssembly) (r : Removal V.n V.P)
    (i : Fin V.n) : r.S i = true ↔ V.P.MustGo r.t i :=
  ⟨fun h => Assembly.Plan.found_mustGo r.found (r.rank i) i le_rfl h,
    Assembly.Plan.mustGo_mem r.closed⟩

/-- How many parts of a loop a message shows. -/
def loopShown : ℕ := 8

/-- Kahn's order: the parts in an order that respects every link, or the parts left over when
some links form a loop. `out[a]` lists the parts in the way of `a`. -/
def kahn (n : ℕ) (out : Array (Array ℕ)) : Array ℕ × Array ℕ := Id.run do
  let mut indeg : Array ℕ := Array.replicate n 0
  for xs in out do
    for b in xs do
      indeg := indeg.modify b (· + 1)
  let mut queue : Array ℕ := ((List.range n).filter (indeg.getD · 0 == 0)).toArray
  let mut head := 0
  let mut order : Array ℕ := #[]
  for _ in [0:n] do
    if h : head < queue.size then
      let a := queue[head]
      head := head + 1
      order := order.push a
      for b in out.getD a #[] do
        indeg := indeg.modify b (· - 1)
        if indeg.getD b 0 == 0 then queue := queue.push b
  let left := ((List.range n).filter (0 < indeg.getD · 0)).toArray
  (order, left)

/-- A loop among the parts left over: each is in the way of the next. `inn[b]` lists the parts
`b` is in the way of. -/
def findLoop (n : ℕ) (inn : Array (Array ℕ)) (left : Array ℕ) : List ℕ := Id.run do
  let isLeft := left.foldl (fun acc i => acc.set! i true) (Array.replicate n false)
  let step (v : ℕ) : ℕ := ((inn.getD v #[]).find? (isLeft.getD · false)).getD v
  let mut v := left.getD 0 0
  for _ in [0:n] do v := step v
  let start := v
  let mut loop : Array ℕ := #[start]
  v := step start
  for _ in [0:n] do
    if v != start then
      loop := loop.push v
      v := step v
  return loop.toList

/-- Breadth-first search from `t` along the links: the parts that must come off, the order in
which they were found, and the link that brought each in. -/
def removalSearch (n : ℕ) (out : Array (Array (ℕ × ℕ))) (t : ℕ) :
    Array Bool × Array ℕ × Array ℕ := Id.run do
  let mut S := (Array.replicate n false).set! t true
  let mut rank := Array.replicate n 0
  let mut edge := Array.replicate n 0
  let mut queue : Array ℕ := #[t]
  let mut head := 0
  for _ in [0:n] do
    if h : head < queue.size then
      let a := queue[head]
      head := head + 1
      for (b, k) in out.getD a #[] do
        if !S.getD b false then
          S := S.set! b true
          rank := rank.set! b queue.size
          edge := edge.set! b k
          queue := queue.push b
  (S, rank, edge)

/-- Validate a raw `assembly` certificate. -/
def verifyAssembly (c : AssemblyLit) : Except String VerifiedAssembly := do
  unless c.kind = "assembly" do throw s!"kind: expected \"assembly\", got \"{c.kind}\""
  let n := c.parts.size
  if hn : n = 0 then throw "parts: none given" else
  let mut idx : Std.HashMap String ℕ := {}
  for nm in c.parts do
    if idx.contains nm then throw s!"parts: \"{nm}\" is listed twice"
    idx := idx.insert nm idx.size
  let find (what nm : String) : Except String ℕ := match idx.get? nm with
    | some i => pure i
    | none => throw s!"{what}: \"{nm}\" is not in the parts list"
  let fin (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  let mut links : Array (ℕ × ℕ) := #[]
  for l in c.inTheWay do
    let a ← find "inTheWay" l.part
    let b ← find "inTheWay" l.blocker
    if a == b then throw s!"inTheWay: \"{l.part}\" cannot be in its own way"
    links := links.push (a, b)
  let P : Assembly.Plan n := ⟨links.map fun (a, b) => (fin a, fin b)⟩
  let out := links.foldl (fun acc (a, b) => acc.modify a (·.push b)) (Array.replicate n #[])
  let name (i : ℕ) : String := c.parts.getD i ""
  -- the order: given, or found
  let (order, given) ← match c.order with
    | some o =>
      let mut xs : Array ℕ := #[]
      for nm in o do xs := xs.push (← find "order" nm)
      if xs.size != n then
        throw s!"order: it lists {xs.size} parts, but there are {n}"
      pure (xs, true)
    | none =>
      let (o, left) := kahn n out
      if left.isEmpty then pure (o, false) else
        let inn := links.foldl (fun acc (a, b) => acc.modify b (·.push a))
          (Array.replicate n #[])
        let loop := findLoop n inn left
        let shown := (loop.take loopShown).map name
        let more := if loop.length > loopShown then " → …" else ""
        throw s!"no assembly order exists: these parts are in each other's way, in a loop: \
          {" → ".intercalate shown}{more} → {name (loop.headD 0)} (each is in the way of the \
          next). Fix: change the design so one of these parts is no longer in the way of the \
          next"
  let posArr := (List.range n).foldl (fun acc s => acc.set! (order.getD s 0) s)
    (Array.replicate n n)
  let pos : Fin n → Fin n := fun i => fin (posArr.getD i 0)
  let ord : Fin n → Fin n := fun s => fin (order.getD s 0)
  -- a planned order that is wrong: the first link it breaks, and an order that works
  if given then
    for i in List.range n do
      if posArr.getD i n == n then throw s!"order: \"{name i}\" is missing"
    for (a, b) in links do
      if posArr.getD b 0 < posArr.getD a 0 then
        let (o, left) := kahn n out
        let fix := if left.isEmpty then s!". Fix: an order that works: \
          {", ".intercalate (o.toList.map name)}" else ""
        throw s!"the order puts \"{name b}\" in before \"{name a}\", but \"{name b}\" is in \
          the way of \"{name a}\"{fix}"
  if hok : P.OrderOk pos ord then
    let mut removals : List (Removal n P) := []
    let outK := (List.range links.size).foldl (fun acc k =>
      let (a, b) := links.getD k (0, 0)
      acc.modify a (·.push (b, k))) (Array.replicate n #[])
    for nm in c.reach.getD #[] do
      let t ← find "reach" nm
      let (S, rank, edge) := removalSearch n outK t
      let Sf : Fin n → Bool := fun i => S.getD i false
      let rf : Fin n → ℕ := fun i => rank.getD i 0
      let ef : Fin n → ℕ := fun i => edge.getD i 0
      if h1 : P.Closed Sf (fin t) then
        if h2 : P.foundB Sf (fin t) rf ef = true then
          removals := removals ++ [⟨fin t, Sf, rf, ef, h1, P.found_of_foundB h2, S⟩]
        else throw "reach: the search does not close (a problem in the checker: please report)"
      else throw "reach: the search does not close (a problem in the checker: please report)"
    pure ⟨n, P, pos, ord, hok, removals, c.parts, given, order⟩
  else throw "order: the check does not close (a problem in the checker: please report)"

/-- The report: the order, and for each part to reach, what comes off first. -/
def assemblyAdvice (V : VerifiedAssembly) : String :=
  let name (i : ℕ) : String := V.names.getD i ""
  let steps := V.steps.toList
  let order := ", ".intercalate (steps.map name)
  let head := if V.given then s!"the planned order works: {order}"
    else s!"an order that works: {order}"
  let reach := V.removals.map fun r =>
    -- latest in, first off
    let off := (steps.reverse.filter fun i => r.flags.getD i false && i != r.t.val).map name
    if off.isEmpty then s!"to reach {name r.t.val}, nothing comes off"
    else if off.length == 1 then s!"to reach {name r.t.val}, take off {off.headD ""}"
    else s!"to reach {name r.t.val}, take off {", ".intercalate off}, in that order"
  head ++ String.join (reach.map ("; " ++ ·))

/-- Parse a JSON string and `verifyAssembly` it. -/
def verifyAssemblyJson (s : String) : Except String VerifiedAssembly := do
  let j ← Json.parse s
  let c ← fromJson? (α := AssemblyLit) j
  verifyAssembly c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeAssembly

open Englib.Run Englib.Cert

/-- Checks `assembly` certificates. -/
def checkAssembly : KindCheck := .simple fun contents => do
  let V ← verifyAssemblyJson contents
  pure ("assembly-order-ok", s!"  ({assemblyAdvice V}; ",
    ["every part and every part in the way of another is listed", "there is room to move \
      each part in and out", "tools and lifting are checked elsewhere"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "assembly", check := checkAssembly }]

end Englib.Cert.Kinds.PracticeAssembly
