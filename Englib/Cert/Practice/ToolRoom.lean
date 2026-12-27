/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.ToolRoom.Defs
public import Std.Data.HashMap

/-!
# Tool-room certificates (JSON)

A `tool-room` certificate claims that a tool fits over each bolt: no obstacle in the way, and
enough free height.

```json
{ "kind": "tool-room", "unit": "mm",
  "tools": [ { "name": "socket 16", "radius": {}, "length": {} } ],
  "fasteners": [ { "name": "flange bolt 1", "x": {}, "y": {}, "tool": "socket 16",
                   "headroom": {} } ],
  "obstacles": [ { "name": "pipe", "x": {}, "y": {}, "radius": {} } ] }
```

All in one view from above, looking down the bolts. `radius`: the circle the tool takes around
the bolt (half a socket's outside diameter). `headroom`: free height above the bolt. Obstacles:
circles that stand in the tool's height range.

## Main definitions

* `Cert.ToolRoomLit`, `Cert.VerifiedToolRoom`, `Cert.verifyToolRoomJson`.

## Main statements

* `Cert.VerifiedToolRoom.room`: every bolt has room for its tool.

## Tags

certificate, JSON, tool access, clearance, assembly
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A tool's size (raw). -/
structure ToolSizeLit where
  /-- Its name, such as `socket 16`. -/
  name : String
  /-- The circle it takes around the bolt. -/
  radius : RatLit
  /-- Its length. -/
  length : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A bolt (raw). -/
structure RoomSiteLit where
  /-- Its name. -/
  name : String
  /-- Position. -/
  x : RatLit
  /-- Position. -/
  y : RatLit
  /-- Its tool, from `tools`. -/
  tool : String
  /-- Free height above it. -/
  headroom : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- An obstacle (raw). -/
structure RoomObstacleLit where
  /-- Its name. -/
  name : String
  /-- Centre. -/
  x : RatLit
  /-- Centre. -/
  y : RatLit
  /-- Radius. -/
  radius : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure ToolRoomLit where
  /-- Must be `"tool-room"`. -/
  kind : String
  /-- Unit of length. -/
  unit : String
  /-- The tools. -/
  tools : Array ToolSizeLit
  /-- The bolts. -/
  fasteners : Array RoomSiteLit
  /-- The obstacles. -/
  obstacles : Array RoomObstacleLit
  deriving FromJson, ToJson, Repr

/-- A verified tool-room certificate. -/
structure VerifiedToolRoom where
  /-- Number of bolts. -/
  n : Nat
  /-- The bolts with their tools. -/
  sites : Fin n → ToolRoom.Site
  /-- The obstacles, sorted along `x`. -/
  obs : Array ToolRoom.Obstacle
  /-- **Proof**: every bolt has room (`ToolRoom.fastCheck_clear`). -/
  ok : ∃ rmax lo hi, ToolRoom.FastCheck sites obs rmax lo hi
  /-- The report. -/
  text : String

/-- Decimal places of the distances shown. -/
def roomDigits : Nat := 2

/-- A fraction at most `√q` (for `q ≥ 0`), to `roomDigits` places. -/
def sqrtLo (q : Rat) : Rat :=
  (Nat.sqrt (q * 10 ^ (2 * roomDigits)).floor.toNat : Rat) / 10 ^ roomDigits

/-- The number of leading entries of a sorted array that pass `p` (true, then false). -/
def countPrefix (a : Array Rat) (p : Rat → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := a.size
  for _ in [0:64] do
    if hi ≤ lo then break
    let mid := (lo + hi) / 2
    if p (a.getD mid 0) then lo := mid + 1 else hi := mid
  return lo

/-- How many problems a refusal lists at most. -/
def roomShown : Nat := 5

/-- Validate a raw `tool-room` certificate. -/
def verifyToolRoom (c : ToolRoomLit) : Except String VerifiedToolRoom := do
  unless c.kind = "tool-room" do throw s!"kind: expected \"tool-room\", got \"{c.kind}\""
  let n := c.fasteners.size
  if n = 0 then throw "fasteners: none given"
  let mut tools : Std.HashMap String (Rat × Rat) := {}
  for t in c.tools do
    checkVector t.name #[t.radius, t.length] 2
    if tools.contains t.name then throw s!"tools: \"{t.name}\" is listed twice"
    unless 0 ≤ t.radius.toRat do throw s!"{t.name}: the radius cannot be negative"
    unless 0 ≤ t.length.toRat do throw s!"{t.name}: the length cannot be negative"
    tools := tools.insert t.name (t.radius.toRat, t.length.toRat)
  let mut sitesA : Array ToolRoom.Site := #[]
  for f in c.fasteners do
    checkVector f.name #[f.x, f.y, f.headroom] 3
    let some (r, len) := tools.get? f.tool
      | throw s!"{f.name}: the tool \"{f.tool}\" is not in the tools list"
    sitesA := sitesA.push ⟨f.x.toRat, f.y.toRat, r, f.headroom.toRat, len⟩
  for o in c.obstacles do
    checkVector o.name #[o.x, o.y, o.radius] 3
    unless 0 ≤ o.radius.toRat do throw s!"{o.name}: the radius cannot be negative"
  -- obstacles sorted along x, with their names
  -- each obstacle with its numbers read once, sorted along x
  let parsed := c.obstacles.toList.map fun o =>
    ((⟨o.x.toRat, o.y.toRat, o.radius.toRat⟩ : ToolRoom.Obstacle), o.name)
  let sorted := (parsed.mergeSort fun a b => decide (a.1.x ≤ b.1.x)).toArray
  let obs := sorted.map (·.1)
  let xs := obs.map (·.x)
  let rmax := obs.foldl (fun m o => max m o.r) 0
  let loA := sitesA.map fun s => countPrefix xs fun x => decide (x + (s.r + rmax) ≤ s.x)
  let hiA := (sitesA.zip loA).map fun (s, lo) =>
    max lo (countPrefix xs fun x => decide (x < s.x + (s.r + rmax)))
  -- the problems, for a refusal
  let mut bad : Array String := #[]
  let mut tight : Option (Rat × String) := none
  for i in List.range n do
    let s := sitesA.getD i default
    let f := c.fasteners.getD i default
    if s.headroom < s.length then
      bad := bad.push s!"{f.name}: {f.tool} is {showShort s.length} {c.unit} long, but only \
        {showShort s.headroom} {c.unit} is free above it"
    for k in List.range' (loA.getD i 0) (hiA.getD i 0 - loA.getD i 0) do
      let o := obs.getD k default
      let d := sqrtLo ((s.x - o.x) ^ 2 + (s.y - o.y) ^ 2)
      let room := d - (s.r + o.r)
      if !(decide (ToolRoom.Far s o)) then
        bad := bad.push s!"{f.name}: {(sorted.getD k default).2} is in the way of \
          {f.tool} (about {showShort (max (roundSig (-room) true) (1 / 10 ^ roomDigits))} \
          {c.unit} too close)"
      else if (tight.map fun (t, _) => decide (room < t)).getD true then
        tight := some (room, s!"{f.name} has {showShort room} {c.unit} to spare from \
          {(sorted.getD k default).2}")
  unless bad.isEmpty do
    let more := if bad.size > roomShown then s!" (and {bad.size - roomShown} more)" else ""
    throw s!"no room for the tool: {"; ".intercalate (bad.toList.take roomShown)}{more}. Fix: \
      move the bolt or the obstacle apart by that much, or use a slimmer or shorter tool"
  let sites : Fin n → ToolRoom.Site := fun i => sitesA.getD i default
  let lo : Fin n → Nat := fun i => loA.getD i 0
  let hi : Fin n → Nat := fun i => hiA.getD i 0
  if h : ToolRoom.FastCheck sites obs rmax lo hi then
    let t := match tight with
      | some (_, txt) => s!"; least room: {txt}"
      | none => "; no obstacle within reach"
    pure ⟨n, sites, obs, ⟨rmax, lo, hi, h⟩,
      s!"{n} bolts, each with room for its tool{t}"⟩
  else throw "tool-room: the check does not close (a problem in the checker: please report)"

/-- `verifyToolRoom` of a certificate's JSON value. -/
def verifyToolRoomOfJson (j : Json) : Except String VerifiedToolRoom := do
  let c ← fromJson? (α := ToolRoomLit) j
  verifyToolRoom c

/-- Parse a JSON string and `verifyToolRoom` it. -/
def verifyToolRoomJson (s : String) : Except String VerifiedToolRoom := do
  let j ← Json.parse s
  verifyToolRoomOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeToolRoom

open Englib.Run Englib.Cert

/-- Checks `tool-room` certificates. -/
def checkToolRoom : KindCheck := .json fun j => do
  let V ← verifyToolRoomOfJson j
  pure ("tool-room-ok", s!"  ({V.text}; ",
    ["the tool sizes (from the maker)", "every obstacle in the tool's height range is listed",
      "the bolts point the same way"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "tool-room", check := checkToolRoom }]

end Englib.Cert.Kinds.PracticeToolRoom
