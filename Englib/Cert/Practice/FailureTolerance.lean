/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.FailureTolerance.Defs
public import Englib.Cert.Basic
public import Std.Data.HashMap

/-!
# Networks that survive k failures (JSON)

A `failure-tolerance` certificate: a network survives any `failures` failed links (or parts,
other than the source and target), shown by `failures + 1` routes from the source to the
target that share no link (no part between the ends). An optional `cut` of links (parts) whose
loss separates the target from the source shows that the network does not survive that many
failures, so the tolerance is exact when the cut has `failures + 1` elements.

```json
{ "kind": "failure-tolerance", "of": "links", "source": "grid", "target": "hospital",
  "parts": ["grid", "A", "B", "hospital"],
  "links": [["grid", "A"], ["grid", "B"], ["A", "hospital"], ["B", "hospital"]],
  "failures": 1, "routes": [["grid", "A", "hospital"], ["grid", "B", "hospital"]],
  "cut": [0, 1] }
```

With `"of": "links"` the cut lists link indices (from 0); with `"of": "parts"`, part names.

## Main definitions

* `Cert.FailureToleranceLit`, `Cert.VerifiedFailureTolerance`, `Cert.verifyFailureToleranceJson`.

## Main statements

In `Englib.Cert.Practice.FailureTolerance.Meaning`:

* `Cert.VerifiedFailureTolerance.survives_links`, `survives_parts`: **any `failures` failed
  links (parts) leave a route from the source to the target.**
* `Cert.VerifiedFailureTolerance.cut_links`, `cut_parts`: **every route uses an element of the
  cut**, so losing the cut separates them.

## Implementation notes

Every step of a route takes a link joining its two parts that no other route takes; each link
and part has one owner, so the check is linear in the size of the network and the routes. The
side of each part comes from one search that avoids the cut.

## Tags

certificate, redundancy, disjoint paths, minimum cut, k failures, fault tolerance, JSON
-/

@[expose] public section

open Englib.Run Englib.SinglePoints Englib.FailureTolerance

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FailureToleranceLit where
  /-- Must be `"failure-tolerance"`. -/
  kind : String
  /-- `"links"` or `"parts"`: what fails. -/
  «of» : String
  /-- The parts. -/
  parts : Array String
  /-- The links, each a pair of part names. -/
  links : Array (Array String)
  /-- Where the routes start. -/
  source : String
  /-- Where they must arrive. -/
  target : String
  /-- How many failures the network survives (claimed). -/
  failures : Nat
  /-- The routes, each a list of part names from the source to the target. -/
  routes : Array (Array String)
  /-- A cut: link indices (`"links"`) or part names (`"parts"`), as JSON. -/
  cut : Option Json := none
  deriving FromJson, ToJson

/-- A verified `failure-tolerance` certificate. -/
structure VerifiedFailureTolerance where
  /-- Number of parts. -/
  n : Nat
  /-- The network. -/
  net : Net n
  /-- Source. -/
  s : Fin n
  /-- Target. -/
  t : Fin n
  /-- Failures of links (`true`) or of parts (`false`). -/
  ofLinks : Bool
  /-- Failures survived. -/
  k : Nat
  /-- The routes. -/
  routes : List (Route n)
  /-- **Proof** that each route goes from `s` to `t`. -/
  walks : ∀ r ∈ routes, Walks net s t r
  /-- **Proof** that there are more routes than failures. -/
  enough : k < routes.length
  /-- The route that owns each link. -/
  linkOwner : Nat → Nat
  /-- The route that owns each part. -/
  partOwner : Fin n → Nat
  /-- **Proof** that the routes are disjoint (links or parts, as `ofLinks`). -/
  disjoint : (ofLinks = true → LinkDisjoint routes linkOwner) ∧
    (ofLinks = false → PartDisjoint routes partOwner)
  /-- The cut of links, if any, with its proof. -/
  linkCut : Option {c : List Nat // ofLinks = true ∧ ∃ side, LinkCut net s t c side}
  /-- The cut of parts, if any, with its proof. -/
  partCut : Option {c : List (Fin n) // ofLinks = false ∧ ∃ side, PartCut net s t c side}

/-- The side of `s` after removing what `blocked` says: a breadth-first search over the links
not blocked, through the parts not blocked. -/
def ftSide (n : Nat) (adj : Array (Array (Nat × Nat))) (s : Nat) (linkOk : Nat → Bool)
    (partOk : Nat → Bool) : Array Bool := Id.run do
  let mut seen := (Array.replicate n false).set! s true
  let mut queue : Array Nat := #[s]
  for qi in [0:n] do
    let some u := queue[qi]? | break
    for (v, li) in adj.getD u #[] do
      if linkOk li && partOk v && !seen.getD v true then
        seen := seen.set! v true
        queue := queue.push v
  return seen

/-- Validate a raw `failure-tolerance` certificate. -/
def verifyFailureTolerance (c : FailureToleranceLit) :
    Except String VerifiedFailureTolerance := do
  unless c.kind = "failure-tolerance" do
    throw s!"kind: expected \"failure-tolerance\", got \"{c.kind}\""
  let ofLinks ← match c.of with
    | "links" => pure true
    | "parts" => pure false
    | o => throw s!"of: expected \"links\" or \"parts\", got \"{o}\""
  let n := c.parts.size
  if hn : n = 0 then throw "parts: none given"
  else
  let mut index : Std.HashMap String Nat := {}
  for p in c.parts do
    if index.contains p then throw s!"parts: \"{p}\" is listed twice"
    index := index.insert p index.size
  let toFin (i : Nat) : Fin n := if h : i < n then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hn⟩
  let find (what name : String) : Except String Nat := match index.get? name with
    | some i => pure i
    | none => throw s!"{what}: there is no part \"{name}\" in \"parts\""
  let mut links : Array (Fin n × Fin n) := #[]
  let mut adj : Array (Array (Nat × Nat)) := Array.replicate n #[]
  -- the links between each pair of parts, smaller index first
  let mut between : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for l in c.links, li in [0:c.links.size] do
    unless l.size = 2 do throw s!"links: link {li} must name two parts"
    let a ← find s!"link {li}" (l.getD 0 "")
    let b ← find s!"link {li}" (l.getD 1 "")
    if a = b then throw s!"link {li}: joins \"{c.parts.getD a ""}\" to itself"
    links := links.push (toFin a, toFin b)
    adj := (adj.modify a (·.push (b, li))).modify b (·.push (a, li))
    let key := (min a b, max a b)
    between := between.insert key ((between.getD key #[]).push li)
  let N : Net n := ⟨links⟩
  let s := toFin (← find "source" c.source)
  let t := toFin (← find "target" c.target)
  if s = t then throw "source and target are the same part"
  -- the routes, each step on a link no other route takes
  let mut routes : List (Route n) := []
  let mut linkOwner : Std.HashMap Nat Nat := {}
  let mut partOwner : Array Nat := Array.replicate n 0
  let mut partTaken : Array Bool := Array.replicate n false
  for r in c.routes, j in [0:c.routes.size] do
    let w := s!"routes[{j}]"
    let ps ← r.toList.mapM fun p => return toFin (← find w p)
    let mut ls : Array Nat := #[]
    for (u, v) in ps.zip ps.tail do
      let key := (min u.val v.val, max u.val v.val)
      let cands := between.getD key #[]
      if cands.isEmpty then
        throw s!"{w}: no link joins \"{c.parts.getD u ""}\" and \"{c.parts.getD v ""}\""
      let free := cands.find? fun li => !(ofLinks && linkOwner.contains li)
      let some li := free | throw s!"{w}: every link between \"{c.parts.getD u ""}\" and \
        \"{c.parts.getD v ""}\" is already taken by another route"
      ls := ls.push li
      linkOwner := linkOwner.insert li j
    unless ofLinks do
      for x in (ps.tail.dropLast) do
        if partTaken.getD x false then
          throw s!"{w}: \"{c.parts.getD x ""}\" is already on another route"
        partTaken := partTaken.set! x true
        partOwner := partOwner.set! x j
    routes := routes ++ [(ps, ls.toList)]
  let lo : Nat → Nat := fun i => linkOwner.getD i 0
  let po : Fin n → Nat := fun x => partOwner.getD x 0
  if hw : ∀ r ∈ routes, Walks N s t r then
  if hk : c.failures < routes.length then
  if hd : (ofLinks = true → LinkDisjoint routes lo) ∧
      (ofLinks = false → PartDisjoint routes po) then
  -- the cut
  let mut lc : Option {c : List Nat // ofLinks = true ∧ ∃ side, LinkCut N s t c side} := none
  let mut pc : Option {c : List (Fin n) // ofLinks = false ∧ ∃ side, PartCut N s t c side} :=
    none
  if let some cj := c.cut then
    if ofLinks then
      let cut ← fromJson? (α := List Nat) cj |>.mapError fun e => s!"cut: {e}"
      let mut inCut : Array Bool := Array.replicate c.links.size false
      for i in cut do
        unless i < c.links.size do throw s!"cut: link {i} out of range"
        inCut := inCut.set! i true
      let seen := ftSide n adj s (fun i => !inCut.getD i true) (fun _ => true)
      let side : Fin n → Bool := fun x => seen.getD x false
      if h : ofLinks = true ∧ LinkCut N s t cut side then lc := some ⟨cut, h.1, side, h.2⟩
      else throw s!"cut: \"{c.target}\" can still be reached from \"{c.source}\" without \
        the links of the cut"
    else
      let names ← fromJson? (α := List String) cj |>.mapError fun e => s!"cut: {e}"
      let cut ← names.mapM fun p => return toFin (← find "cut" p)
      let mut inCut : Array Bool := Array.replicate n false
      for x in cut do inCut := inCut.set! x true
      let seen := ftSide n adj s (fun _ => true) (fun x => !inCut.getD x true)
      let side : Fin n → Bool := fun x => seen.getD x false
      if h : ofLinks = false ∧ PartCut N s t cut side then pc := some ⟨cut, h.1, side, h.2⟩
      else throw s!"cut: \"{c.target}\" can still be reached from \"{c.source}\" without \
        the parts of the cut (or the cut holds the source or the target)"
  pure ⟨n, N, s, t, ofLinks, c.failures, routes, hw, hk, lo, po, hd, lc, pc⟩
  else throw "routes: two routes share a link or a part"
  else throw s!"failures: {c.failures} claimed, but {routes.length} routes survive only \
    {routes.length - 1} (one more route than failures is needed)"
  else throw "routes: a route does not go from the source to the target"

/-- `verifyFailureTolerance` of a certificate's JSON value. -/
def verifyFailureToleranceOfJson (j : Json) : Except String VerifiedFailureTolerance := do
  let c ← fromJson? (α := FailureToleranceLit) j
  verifyFailureTolerance c

/-- Parse a JSON string and `verifyFailureTolerance` it. -/
def verifyFailureToleranceJson (s : String) : Except String VerifiedFailureTolerance := do
  let j ← Json.parse s
  verifyFailureToleranceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeFailureTolerance

open Englib.Run Englib.Cert

/-- Checks `failure-tolerance` certificates. -/
def checkFailureTolerance : KindCheck := .json fun j => do
  let V ← verifyFailureToleranceOfJson j
  let what := if V.ofLinks then "links" else "parts"
  let cutLen := match V.linkCut, V.partCut with
    | some c, _ => some c.1.length
    | _, some c => some c.1.length
    | _, _ => none
  let exact := match cutLen with
    | some l => if l = V.k + 1 then s!"; exactly: losing the {l} {what} of the cut separates \
        them" else s!"; losing the {l} {what} of the cut separates them"
    | none => ""
  pure ("survives",
    s!"  (any {V.k} failed {what} leave a route: {V.routes.length} routes share no \
      {if V.ofLinks then "link" else "part"}{exact}; ",
    ["the network: every link and part that matters is listed, both ways",
      "that the route left carries the demand (ratings, capacities) is checked elsewhere",
      "failures that are not independent (one fire, one trench) count as one part"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "failure-tolerance", check := checkFailureTolerance }]

end Englib.Cert.Kinds.PracticeFailureTolerance
