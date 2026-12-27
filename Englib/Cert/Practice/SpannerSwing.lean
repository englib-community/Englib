/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.ToolRoom
public import Englib.Practice.SpannerSwing.Defs

/-!
# Spanner-swing certificates (JSON)

A `spanner-swing` certificate claims that an open-end spanner can swing around each bolt
without touching any obstacle.

```json
{ "kind": "spanner-swing", "unit": "mm",
  "spanners": [ { "name": "spanner 13", "length": {}, "width": {} } ],
  "fasteners": [ { "name": "motor bolt 1", "x": {}, "y": {}, "spanner": "spanner 13",
                   "start": { "x": {}, "y": {} }, "finish": { "x": {}, "y": {} } } ],
  "obstacles": [ { "name": "pipe", "x": {}, "y": {}, "radius": {} } ] }
```

All in one view from above, looking down the bolts. `length`: from the bolt's centre to the far
end of the spanner. `width`: the spanner's widest part (usually the head). `start` and `finish`:
the direction the handle points at the start and at the end of the swing (only the direction
counts); the swing is the shorter turn between them, less than half a turn. Obstacles: circles
at the height of the spanner.

## Main definitions

* `Cert.SpannerSwingLit`, `Cert.VerifiedSpannerSwing`, `Cert.verifySpannerSwingJson`.

## Main statements

* `Cert.VerifiedSpannerSwing.room`: every spanner can swing without touching any obstacle.

## Tags

certificate, JSON, tool access, spanner, wrench, clearance, assembly
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open SpannerSwing (Vec Wall Witness dot cross len2 side1 side2 avoid)

/-- A spanner's size (raw). -/
structure SpannerLit where
  /-- Its name, such as `spanner 13`. -/
  name : String
  /-- From the bolt's centre to the far end. -/
  length : RatLit
  /-- Its widest part. -/
  width : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A direction in the view from above (raw). -/
structure DirLit where
  /-- Along `x`. -/
  x : RatLit
  /-- Along `y`. -/
  y : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A bolt and its swing (raw). -/
structure SwingSiteLit where
  /-- Its name. -/
  name : String
  /-- Position. -/
  x : RatLit
  /-- Position. -/
  y : RatLit
  /-- Its spanner, from `spanners`. -/
  spanner : String
  /-- Where the handle points at the start. -/
  start : DirLit
  /-- Where the handle points at the end. -/
  finish : DirLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure SpannerSwingLit where
  /-- Must be `"spanner-swing"`. -/
  kind : String
  /-- Unit of length. -/
  unit : String
  /-- The spanners. -/
  spanners : Array SpannerLit
  /-- The bolts. -/
  fasteners : Array SwingSiteLit
  /-- The obstacles. -/
  obstacles : Array RoomObstacleLit
  deriving FromJson, ToJson, Repr

/-- A verified spanner-swing certificate. -/
structure VerifiedSpannerSwing where
  /-- Number of bolts. -/
  n : Nat
  /-- The bolts with their swings. -/
  sw : Fin n → SpannerSwing.Swing
  /-- The obstacles. -/
  obs : Array ToolRoom.Obstacle
  /-- **Proof**: the check of every swing (`clear_of_checkB`: every spanner can swing). -/
  ok : ∃ useY rmax lo hi walls wit, SpannerSwing.checkB sw obs useY rmax lo hi walls wit = true
  /-- The report. -/
  text : String

/-- Decimal places of the directions the checker builds (untrusted; any value is sound). -/
def swingDigits : Nat := 6

/-- How finely the checker first cuts the swing: into `2 ^ swingDepth` pieces. -/
def swingDepth : Nat := 4

/-- How finely it cuts the swing when the first cut cannot clear an obstacle. -/
def swingDepthFine : Nat := 8

/-- A fraction at most `√q`, to `swingDigits` places. -/
def swingSqrtDown (q : Rat) : Rat :=
  (Nat.sqrt (q * 10 ^ (2 * swingDigits)).floor.toNat : Rat) / 10 ^ swingDigits

/-- A fraction at least `√q`, to `swingDigits` places. -/
def swingSqrtUp (q : Rat) : Rat :=
  let s := swingSqrtDown q
  if s ^ 2 = q then s else s + 1 / 10 ^ swingDigits

/-- `q` rounded to `swingDigits` places. -/
def swingRound (q : Rat) : Rat := (q * 10 ^ swingDigits).floor / 10 ^ swingDigits

/-- About the same direction as `v`, with length about 1. -/
def unitish (v : Vec) : Vec :=
  let l := swingSqrtUp (len2 v)
  if l = 0 then v else (swingRound (v.1 / l), swingRound (v.2 / l))

/-- A direction between `a` and `e` (both of length about 1, `e` counterclockwise from `a`). -/
def midDir (a e : Vec) : Vec :=
  if dot a e < 0 then (-a.2, a.1) else unitish (a.1 + e.1, a.2 + e.2)

/-- Directions from `a` to `e`, in turning order, cut `depth` times in two. -/
def dirsBetween (a e : Vec) : Nat → List Vec
  | 0 => [a]
  | d + 1 => let m := midDir a e; dirsBetween a m d ++ dirsBetween m e d

/-- The walls of a swing: its two sides, then a wall beyond reach for each direction. -/
def swingWalls (s : SpannerSwing.Swing) (depth : Nat) : Array Wall :=
  let a := unitish s.a
  let e := unitish s.e
  let round := (dirsBetween a e depth ++ [e]).map fun u => (u, s.L * swingSqrtUp (len2 u))
  #[(side1 s, 0), (side2 s, 0)] ++ round.toArray

/-- A witness from walls `j` and `k`: the corner where they meet, and the line from that corner
toward the obstacle. -/
def cornerWitness (walls : Array Wall) (d : Vec) (j k : Nat) : Witness :=
  let (g, h) := walls.getD j default
  let (g', h') := walls.getD k default
  let det := cross g g'
  if det = 0 then none else
  -- the corner v: g · v = h, g' · v = h'
  let v : Vec := ((h * g'.2 - h' * g.2) / det, (g.1 * h' - g'.1 * h) / det)
  let W : Vec := (d.1 - v.1, d.2 - v.2)
  some (j, k, cross W g' / det, cross g W / det)

/-- Find how an obstacle is cleared, or `none` if no try works. -/
def findWitness (s : SpannerSwing.Swing) (walls : Array Wall) (d : Vec) (ρ : Rat) :
    Option Witness := Id.run do
  if avoid s walls d ρ none then return some none
  let m := walls.size
  -- the two sides of the slice alone: the usual case for an obstacle beside the swing
  for j in [0, 1] do
    let w : Witness := some (j, j, 1, 0)
    if j < m && avoid s walls d ρ w then return some w
  -- corners: start tip, between round walls, end tip, the bolt itself
  let corners := [(0, 2)] ++ (List.range (m - 3)).map (fun j => (j + 2, j + 3)) ++
    [(m - 1, 1), (0, 1)]
  for (j, k) in corners do
    let w := cornerWitness walls d j k
    if w.isSome && avoid s walls d ρ w then return some w
  for j in List.range' 2 (m - 2) do
    let w : Witness := some (j, j, 1, 0)
    if avoid s walls d ρ w then return some w
  return none

/-- About how far the obstacle's centre `d` is from the swept slice (untrusted, for the
report). `a` and `e` are the start and end directions with length about 1. -/
def sliceDistance (s : SpannerSwing.Swing) (a e : Vec) (d : Vec) : Rat :=
  let segDist (u : Vec) : Rat :=
    let A : Vec := (s.L * u.1, s.L * u.2)
    let t := if len2 A = 0 then 0 else max 0 (min 1 (dot d A / len2 A))
    swingSqrtDown (len2 (d.1 - t * A.1, d.2 - t * A.2))
  if 0 ≤ cross a d ∧ 0 ≤ cross d e then max 0 (swingSqrtDown (len2 d) - s.L)
  else min (segDist a) (segDist e)

/-- Validate a raw `spanner-swing` certificate. -/
def verifySpannerSwing (c : SpannerSwingLit) : Except String VerifiedSpannerSwing := do
  unless c.kind = "spanner-swing" do throw s!"kind: expected \"spanner-swing\", got \"{c.kind}\""
  let n := c.fasteners.size
  if n = 0 then throw "fasteners: none given"
  let mut spanners : Std.HashMap String (Rat × Rat) := {}
  for t in c.spanners do
    checkVector t.name #[t.length, t.width] 2
    if spanners.contains t.name then throw s!"spanners: \"{t.name}\" is listed twice"
    unless 0 ≤ t.length.toRat ∧ 0 ≤ t.width.toRat do
      throw s!"{t.name}: the length and width cannot be negative"
    spanners := spanners.insert t.name (t.length.toRat, t.width.toRat / 2)
  let mut swA : Array SpannerSwing.Swing := #[]
  for f in c.fasteners do
    checkVector f.name #[f.x, f.y, f.start.x, f.start.y, f.finish.x, f.finish.y] 6
    let some (L, w) := spanners.get? f.spanner
      | throw s!"{f.name}: the spanner \"{f.spanner}\" is not in the spanners list"
    let a : Vec := (f.start.x.toRat, f.start.y.toRat)
    let e : Vec := (f.finish.x.toRat, f.finish.y.toRat)
    if len2 a = 0 ∨ len2 e = 0 then
      throw s!"{f.name}: \"start\" and \"finish\" must be directions, not (0, 0)"
    if cross a e = 0 ∧ dot a e < 0 then
      throw s!"{f.name}: \"start\" and \"finish\" point opposite ways (half a turn): split the \
        swing in two, or give a swing of less than half a turn"
    -- the swing turns counterclockwise from a to e
    let (a, e) := if cross a e < 0 then (e, a) else (a, e)
    swA := swA.push ⟨f.x.toRat, f.y.toRat, a, e, L, w⟩
  for o in c.obstacles do
    checkVector o.name #[o.x, o.y, o.radius] 3
    unless 0 ≤ o.radius.toRat do throw s!"{o.name}: the radius cannot be negative"
  -- each obstacle with its numbers read once
  let parsed := c.obstacles.toList.map fun o =>
    ((⟨o.x.toRat, o.y.toRat, o.radius.toRat⟩ : ToolRoom.Obstacle), o.name)
  let rmax := parsed.foldl (fun m o => max m o.1.r) 0
  -- sort along x or y: the axis that leaves fewer obstacles within reach of each bolt
  let along (useY : Bool) :=
    let key (o : ToolRoom.Obstacle × String) : Rat := if useY then o.1.y else o.1.x
    let sorted := (parsed.mergeSort fun a b => decide (key a ≤ key b)).toArray
    let xs := sorted.map key
    -- each bolt's window: from its position minus its reach to its position plus its reach
    let ends := swA.map fun s =>
      let pos := SpannerSwing.pick useY (s.x, s.y)
      let reach := s.L + s.w + rmax
      (pos - reach, pos + reach)
    let loA := ends.map fun (lo, _) => countPrefix xs fun x => decide (x ≤ lo)
    let hiA := (ends.zip loA).map fun ((_, hi), lo) =>
      max lo (countPrefix xs fun x => decide (x < hi))
    let pairs := (loA.zip hiA).foldl (fun t (lo, hi) => t + (hi - lo)) 0
    (sorted, loA, hiA, pairs)
  let (sortedX, loX, hiX, pairsX) := along false
  let (sortedY, loY, hiY, pairsY) := along true
  let useY := pairsY < pairsX
  let (sorted, loA, hiA) := if useY then (sortedY, loY, hiY) else (sortedX, loX, hiX)
  let obs := sorted.map (·.1)
  let mut wallsA : Array (Array Wall) := #[]
  let mut witA : Array (Array Witness) := #[]
  let mut bad : Array String := #[]
  let mut tight : Option (Rat × String) := none
  let mut cache : Std.HashMap (String × Nat) (Array Wall) := {}
  for i in List.range n do
    let s := swA.getD i default
    let f := c.fasteners.getD i default
    let lo := loA.getD i 0
    let ks := List.range' lo (hiA.getD i 0 - lo)
    -- try the first cut, then the fine one
    let tryWalls (walls : Array Wall) : Array (Option Witness) :=
      (ks.map fun k => let o := obs.getD k default
        findWitness s walls (SpannerSwing.rel s o) (o.r + s.w)).toArray
    -- most bolts have nothing within reach: then no walls are needed
    let far := tryWalls #[]
    -- bolts with the same swing and spanner share their walls
    let key := s!"{s.a.1} {s.a.2} {s.e.1} {s.e.2} {s.L}"
    let (walls, found) ← if far.all (·.isSome) then pure (#[], far) else do
      let walls0 ← match cache.get? (key, swingDepth) with
        | some ws => pure ws
        | none => do
          let ws := swingWalls s swingDepth
          cache := cache.insert (key, swingDepth) ws
          pure ws
      let found0 := tryWalls walls0
      if found0.all (·.isSome) then pure (walls0, found0) else
        let walls1 := swingWalls s swingDepthFine
        pure (walls1, tryWalls walls1)
    -- keep only the walls the proof uses: often just the two sides
    let used := found.all fun fw => match fw with
      | some (some (j, k, _, _)) => j < 2 && k < 2
      | _ => true
    wallsA := wallsA.push (if used then walls.extract 0 2 else walls)
    let ua := if ks.isEmpty then s.a else unitish s.a
    let ue := if ks.isEmpty then s.e else unitish s.e
    witA := witA.push (found.map (·.getD none))
    for k in ks, fw in found do
      let o := obs.getD k default
      let name := (sorted.getD k default).2
      let room := sliceDistance s ua ue (SpannerSwing.rel s o) - (o.r + s.w)
      if fw.isNone then
        let why := if room < 0 then
          s!"about {showShort (max (roundSig (-room) true) (1 / 10 ^ roomDigits))} \
            {c.unit} too close"
        else "so close that it cannot be shown clear"
        bad := bad.push s!"{f.name}: {name} is in the way of {f.spanner} as it turns ({why})"
      else if (tight.map fun (t, _) => decide (room < t)).getD true then
        tight := some (room, s!"{f.name} has {showShort room} {c.unit} to spare from {name}")
  unless bad.isEmpty do
    let more := if bad.size > roomShown then s!" (and {bad.size - roomShown} more)" else ""
    throw s!"no room to swing the spanner: {"; ".intercalate (bad.toList.take roomShown)}\
      {more}. Fix: move the bolt or the obstacle apart by that much, swing through a smaller \
      angle or a different way, or use a shorter or slimmer spanner"
  let sw : Fin n → SpannerSwing.Swing := fun i => swA.getD i default
  let lo : Fin n → Nat := fun i => loA.getD i 0
  let hi : Fin n → Nat := fun i => hiA.getD i 0
  let walls : Fin n → Array Wall := fun i => wallsA.getD i #[]
  let wit : Fin n → Nat → Witness := fun i k => (witA.getD i #[]).getD (k - lo i) none
  if h : SpannerSwing.checkB sw obs useY rmax lo hi walls wit = true then
    let t := match tight with
      | some (_, txt) => s!"; least room: {txt}"
      | none => "; no obstacle within reach"
    pure ⟨n, sw, obs, ⟨useY, rmax, lo, hi, walls, wit, h⟩,
      s!"{n} bolts, each with room to swing its spanner{t}"⟩
  else throw "spanner-swing: the check does not close (a problem in the checker: please report)"

/-- `verifySpannerSwing` of a certificate's JSON value. -/
def verifySpannerSwingOfJson (j : Json) : Except String VerifiedSpannerSwing := do
  let c ← fromJson? (α := SpannerSwingLit) j
  verifySpannerSwing c

/-- Parse a JSON string and `verifySpannerSwing` it. -/
def verifySpannerSwingJson (s : String) : Except String VerifiedSpannerSwing := do
  let j ← Json.parse s
  verifySpannerSwingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeSpannerSwing

open Englib.Run Englib.Cert

/-- Checks `spanner-swing` certificates. -/
def checkSpannerSwing : KindCheck := .json fun j => do
  let V ← verifySpannerSwingOfJson j
  pure ("spanner-swing-ok", s!"  ({V.text}; ",
    ["the spanner sizes (from the maker)", "every obstacle at the spanner's height is listed",
      "the bolts point the same way"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "spanner-swing", check := checkSpannerSwing }]

end Englib.Cert.Kinds.PracticeSpannerSwing
