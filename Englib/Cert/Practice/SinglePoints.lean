/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.SinglePoints
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Single-point certificates (JSON)

A `single-points` certificate gives a network of parts and links, a `source` and a `target`.
The checker names every single point of failure between them and proves the list is exact.

```json
{ "kind": "single-points", "source": "grid", "target": "pump",
  "parts": ["grid", "breaker A", "breaker B", "panel", "pump"],
  "links": [["grid", "breaker A"], ["grid", "breaker B"], ["breaker A", "panel"],
            ["breaker B", "panel"], ["panel", "pump"]],
  "redundant": true }
```

Links work both ways. `redundant` (optional): refuse if there is any single point of failure.

## Main definitions

* `Cert.SinglePointsLit`, `Cert.VerifiedSinglePoints`, `Cert.verifySinglePointsJson`.

## Main statements

* `Cert.VerifiedSinglePoints.cut`: every route from the source to the target passes through each
  part named.
* `Cert.VerifiedSinglePoints.avoid`: every other part has a way around.

## Implementation notes

The search is untrusted. It finds one route, then, stretch by stretch, a second route that
shares no part with it (a breadth-first search for an augmenting path, with each part allowed
once). Where none exists, the part where the search stops is a single point. Each part is
visited a bounded number of times, so the search grows with the size of the network.

## Tags

certificate, JSON, single point of failure, redundancy, network
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SinglePointsLit where
  /-- Must be `"single-points"`. -/
  kind : String
  /-- The parts. -/
  parts : Array String
  /-- The links, each a pair of part names. -/
  links : Array (Array String)
  /-- Where the routes start. -/
  source : String
  /-- Where they must arrive. -/
  target : String
  /-- Refuse if there is any single point of failure. -/
  redundant : Option Bool := none
  deriving FromJson, ToJson, Repr

/-- A verified single-points certificate. -/
structure VerifiedSinglePoints where
  /-- Number of parts. -/
  n : ℕ
  /-- The network. -/
  net : SinglePoints.Net n
  /-- Source. -/
  s : Fin n
  /-- Target. -/
  t : Fin n
  /-- The witness, with the single points. -/
  W : SinglePoints.Witness n
  /-- **Proof** of the check. -/
  ok : SinglePoints.Check net s t W
  /-- The report. -/
  text : String

/-- **Every route from the source to the target passes through each part named.** -/
theorem VerifiedSinglePoints.cut (V : VerifiedSinglePoints) {i : ℕ} (hi : i < V.W.cut.size)
    {p : List (Fin V.n)} (hp : V.net.Walk V.s V.t p) : V.W.cut[i] ∈ p :=
  SinglePoints.cut V.ok hi hp

/-- **Every other part has a way around: a route from the source to the target without it.** -/
theorem VerifiedSinglePoints.avoid (V : VerifiedSinglePoints) {w : Fin V.n} (hs : w ≠ V.s)
    (ht : w ≠ V.t) (hw : w ∉ V.W.cut) : ∃ p, V.net.Walk V.s V.t p ∧ w ∉ p :=
  SinglePoints.avoid V.ok hs ht hw

/-- How many parts a message names at most. -/
def spShown : ℕ := 5

/-- A list of names, at most `spShown`, with how many more. -/
def spList (names : List String) : String :=
  let more := if names.length > spShown then s!" (and {names.length - spShown} more)" else ""
  s!"{", ".intercalate (names.take spShown)}{more}"

/-- Two routes from `st` to `target`, sharing no part in between. They come from the first
route (its positions `startPos` to `targetPos`; `posA` gives each part's position) and from a
second path found by the search (its parent pointers). Each route: its parts, and the link
used at each step. -/
def spTwoRoutes (n st target startPos targetPos : ℕ) (pNodes pLinks : Array ℕ)
    (posA : Array (Option ℕ)) (parIn parOut : Array (ℕ × Bool × ℕ)) :
    Except String (Array (List ℕ × List ℕ)) := do
  let internal := "single-points: the search went wrong (a problem in the checker: please \
    report)"
  -- the steps of the route undone, by position; and the links added
  let mut undone : Std.HashSet ℕ := {}
  let mut added : Array (ℕ × ℕ × ℕ) := #[]
  -- walk back from (target, in) to (st, out)
  let mut cur : ℕ × Bool := (target, false)
  let mut fin := false
  for _ in [0:2 * n + 2] do
    if fin then break
    else
      let (x, out) := cur
      if out && x == st then fin := true
      else if !out then
        let (u, rev, l) := parIn.getD x (0, false, 0)
        if rev then cur := (x, true)
        else
          added := added.push (u, x, l)
          cur := (u, true)
      else
        let (u, rev, _) := parOut.getD x (0, false, 0)
        if rev then
          -- undo the route's step from x to u
          let some j := posA.getD x none | throw internal
          undone := undone.insert j
          cur := (u, false)
        else cur := (x, false)
  unless fin do throw internal
  -- the next part after each part, and the two first steps
  let mut next : Std.HashMap ℕ (ℕ × ℕ) := {}
  let mut first : Array (ℕ × ℕ) := #[]
  let mut arcs : Array (ℕ × ℕ × ℕ) := added
  for j in [startPos:targetPos] do
    if !undone.contains j then
      arcs := arcs.push (pNodes.getD j 0, pNodes.getD (j + 1) 0, pLinks.getD j 0)
  for (u, v, l) in arcs do
    if u == st then first := first.push (v, l) else next := next.insert u (v, l)
  unless first.size = 2 do throw internal
  let mut out : Array (List ℕ × List ℕ) := #[]
  for (v, l) in first do
    let mut ns : Array ℕ := #[st, v]
    let mut ls : Array ℕ := #[l]
    let mut c := v
    for _ in [0:n] do
      if c == target then break
      else
        let some (w, l') := next.get? c | throw internal
        ns := ns.push w
        ls := ls.push l'
        c := w
    out := out.push (ns.toList, ls.toList)
  return out

/-- Validate a raw `single-points` certificate. -/
def verifySinglePoints (c : SinglePointsLit) : Except String VerifiedSinglePoints := do
  unless c.kind = "single-points" do
    throw s!"kind: expected \"single-points\", got \"{c.kind}\""
  let n := c.parts.size
  if hn : n = 0 then throw "parts: none given"
  else
  let internal := "single-points: the search went wrong (a problem in the checker: please \
    report)"
  let mut index : Std.HashMap String ℕ := {}
  for p in c.parts do
    if index.contains p then throw s!"parts: \"{p}\" is listed twice"
    index := index.insert p index.size
  let toFin (i : ℕ) : Fin n := if h : i < n then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hn⟩
  let find (what name : String) : Except String ℕ := match index.get? name with
    | some i => pure i
    | none => throw s!"{what}: there is no part \"{name}\" in \"parts\""
  let name (i : ℕ) : String := c.parts.getD i ""
  let mut links : Array (ℕ × ℕ) := #[]
  let mut adj : Array (Array (ℕ × ℕ)) := Array.replicate n #[]
  for l in c.links, li in [0:c.links.size] do
    unless l.size = 2 do throw s!"links: link {li + 1} must name two parts"
    let a ← find s!"link {li + 1}" (l.getD 0 "")
    let b ← find s!"link {li + 1}" (l.getD 1 "")
    if a = b then throw s!"link {li + 1}: joins \"{name a}\" to itself"
    links := links.push (a, b)
    adj := (adj.modify a (·.push (b, li))).modify b (·.push (a, li))
  let s ← find "source" c.source
  let t ← find "target" c.target
  if s = t then throw "source and target are the same part"
  -- 1. one route from s to t, breadth-first
  let mut par : Array (ℕ × ℕ) := Array.replicate n (0, 0)
  let mut seen := (Array.replicate n false).set! s true
  let mut queue : Array ℕ := #[s]
  for qi in [0:n] do
    let some u := queue[qi]? | break
    for (v, li) in adj.getD u #[] do
      unless seen.getD v true do
        seen := seen.set! v true
        par := par.set! v (u, li)
        queue := queue.push v
  unless seen.getD t false do
    throw s!"\"{c.target}\" cannot be reached from \"{c.source}\" at all: no route joins them. \
      Fix: check the links"
  let mut back : Array ℕ := #[t]
  let mut backL : Array ℕ := #[]
  for _ in [0:n] do
    let x := back.back?.getD s
    if x == s then break
    else
      let (u, l) := par.getD x (0, 0)
      back := back.push u
      backL := backL.push l
  let pNodes := back.reverse
  let pLinks := backL.reverse
  let mut posA : Array (Option ℕ) := Array.replicate n none
  for v in pNodes, j in [0:pNodes.size] do
    posA := posA.set! v (some j)
  -- 2. stretch by stretch: a second route sharing no part, or the single point that stops it
  let mut visIn := Array.replicate n false
  let mut visOut := Array.replicate n false
  -- parents: for (v, in): (u, from v's own out side?, link); for (v, out): (u, backwards?, link)
  let mut parIn : Array (ℕ × Bool × ℕ) := Array.replicate n (0, false, 0)
  let mut parOut : Array (ℕ × Bool × ℕ) := Array.replicate n (0, false, 0)
  let mut startPos := 0
  let mut cuts : Array ℕ := #[]
  let mut routes : Array (List ℕ × List ℕ) := #[]
  let mut done := false
  for _ in [0:n] do
    if done then break
    else
      let st := pNodes.getD startPos s
      visOut := visOut.set! st true
      let mut q : Array (ℕ × Bool) := #[(st, true)]
      for qi in [0:2 * n + 2] do
        let some x := q[qi]? | break
        let (v, out) := x
        -- `v` carries the route here when it lies on it after the start
        let onRoute := match posA.getD v none with
          | some j => decide (startPos < j)
          | none => false
        if out then
          for (w, li) in adj.getD v #[] do
            unless visIn.getD w true do
              visIn := visIn.set! w true
              parIn := parIn.set! w (v, false, li)
              q := q.push (w, false)
          if onRoute && !(visIn.getD v true) then
            visIn := visIn.set! v true
            parIn := parIn.set! v (v, true, 0)
            q := q.push (v, false)
        else if v != t then
          if !onRoute then
            unless visOut.getD v true do
              visOut := visOut.set! v true
              parOut := parOut.set! v (v, false, 0)
              q := q.push (v, true)
          else
            let j := (posA.getD v none).getD 0
            let u := pNodes.getD (j - 1) s
            unless visOut.getD u true do
              visOut := visOut.set! u true
              parOut := parOut.set! u (v, true, pLinks.getD (j - 1) 0)
              q := q.push (u, true)
      if visIn.getD t false then
        let two ← spTwoRoutes n st t startPos (pNodes.size - 1) pNodes pLinks posA parIn
          parOut
        routes := routes ++ two
        done := true
      else
        -- the first part on the route reached on its way in but not out
        let mut cutPos : Option ℕ := none
        for j in [startPos + 1:pNodes.size] do
          let v := pNodes.getD j 0
          if visIn.getD v false && !(visOut.getD v false) then
            cutPos := some j
            break
        let some j := cutPos | throw internal
        let cv := pNodes.getD j 0
        let two ← spTwoRoutes n st cv startPos j pNodes pLinks posA parIn parOut
        routes := routes ++ two
        cuts := cuts.push cv
        startPos := j
  unless done do throw internal
  let k := cuts.size
  -- 3. levels: 2b in stretch b, 2i + 1 at the i-th single point
  let mut isCut := Array.replicate n false
  for cv in cuts do isCut := isCut.set! cv true
  let mut level := Array.replicate n 0
  let mut set := Array.replicate n false
  for cv in cuts, i in [0:k] do
    level := level.set! cv (2 * i + 1)
    set := set.set! cv true
  for b in [0:k + 1] do
    let root := if b = 0 then s else cuts.getD (b - 1) s
    set := set.set! root true
    let mut q : Array ℕ := #[root]
    for qi in [0:n + 1] do
      let some x := q[qi]? | break
      for (w, _) in adj.getD x #[] do
        unless set.getD w true do
          set := set.set! w true
          level := level.set! w (2 * b)
          q := q.push w
  -- 4. owners: the route each part lies on, inside its stretch
  let entryOf (b : ℕ) : ℕ := if b = 0 then s else cuts.getD (b - 1) s
  let exitOf (b : ℕ) : ℕ := if b < k then cuts.getD b s else t
  let mut owner := Array.replicate n 0
  for (ns, _) in routes, j in [0:routes.size] do
    for x in ns do
      if x != entryOf (j / 2) && x != exitOf (j / 2) then owner := owner.set! x j
  let net : SinglePoints.Net n := ⟨links.map fun (a, b) => (toFin a, toFin b)⟩
  let W : SinglePoints.Witness n :=
    ⟨cuts.map toFin, fun x => level.getD x 0,
      routes.map fun (ns, ls) => (ns.map toFin, ls), fun x => owner.getD x 0⟩
  let cutNames := cuts.toList.map fun cv => s!"\"{name cv}\""
  -- around each single point: the parts just before and after it on the route
  let around := cuts.toList.map fun cv =>
    let j := (posA.getD cv none).getD 0
    s!"from \"{name (pNodes.getD (j - 1) s)}\" to \"{name (pNodes.getD (j + 1) t)}\" \
      (around \"{name cv}\")"
  if c.redundant == some true && k > 0 then
    let what := if k = 1 then s!"{spList cutNames} is a single point of failure: every route \
        from \"{c.source}\" to \"{c.target}\" passes through it. Fix: add a route around it, \
        for example a link {spList around}"
      else s!"{k} single points of failure between \"{c.source}\" and \"{c.target}\": \
        {spList cutNames}. If any one of them fails, \"{c.target}\" is cut off. Fix: add a \
        route around each, for example a link {spList around}"
    throw what
  if h : SinglePoints.checkB net (toFin s) (toFin t) W = true then
    let text := if k = 0 then s!"no single point of failure between \"{c.source}\" and \
        \"{c.target}\": if any one part fails, a route remains (proved)"
      else s!"{k} single point{if k = 1 then "" else "s"} of failure between \"{c.source}\" \
        and \"{c.target}\": {spList cutNames}. If any one of them fails, \"{c.target}\" is cut \
        off; every other part has a way around (both proved)"
    pure ⟨n, net, toFin s, toFin t, W, SinglePoints.check_of_checkB h, text⟩
  else throw internal

/-- Parse a JSON string and `verifySinglePoints` it. -/
def verifySinglePointsJson (s : String) : Except String VerifiedSinglePoints := do
  let j ← Json.parse s
  let c ← fromJson? (α := SinglePointsLit) j
  verifySinglePoints c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeSinglePoints

open Englib.Run Englib.Cert

/-- Checks `single-points` certificates. -/
def checkSinglePoints : KindCheck := .simple fun contents => do
  let V ← verifySinglePointsJson contents
  pure ("single-points-exact", s!"  ({V.text}; ",
    ["the list of parts and links is complete", "a failed part stops carrying; it does not \
      make new links"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "single-points", check := checkSinglePoints }]

end Englib.Cert.Kinds.PracticeSinglePoints
