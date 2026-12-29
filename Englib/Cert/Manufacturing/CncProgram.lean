/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Run.Sha256
public import Englib.Manufacturing.Cnc.Defs

/-!
# CNC program certificates (JSON)

A `cnc-program` certificate claims that a milling program stays within a machine and touches no
obstacle: at **every point** of every move, not only at the corners or at sampled steps.

```json
{ "kind": "cnc-program", "unit": "mm",
  "program": "G21 G90 G54\nT1 M6\nG0 X0 Y0 Z30\nM3 S8000\nG1 Z-3 F200\n...",
  "programSha256": "…",
  "start": [0, 0, 300],
  "offsets": [ { "code": "G54", "at": [250, 200, 100] } ],
  "machine": { "travel": { "min": [0, 0, 0], "max": [500, 400, 300] },
               "maxFeed": 3000, "spindle": { "min": 1000, "max": 12000 } },
  "tools": [ { "number": 1, "cylinders": [
      { "radius": 6, "bottom": 0, "top": 30, "cutting": true },
      { "radius": 20, "bottom": 30, "top": 80 } ] } ],
  "obstacles": [ { "name": "clamp A", "z": [80, 110],
                   "triangles": [ [[210, 230], [290, 230], [290, 250]],
                                  [[210, 230], [290, 250], [210, 250]] ] } ] }
```

All lengths are in millimetres, with at most three decimals, in the machine's coordinates.

## Main definitions

* `Cert.CncProgramLit`, `Cert.VerifiedCncProgram`, `Cert.verifyCncProgramJson`.

## Main statements

* `Cert.VerifiedCncProgram.safe` (in `Englib.Cert.Manufacturing.CncProgram.Meaning`): every move
  of the program is allowed by the machine, and no cylinder of its tool contains a point of any
  obstacle, at any place of the tool tip.

## Tags

certificate, JSON, CNC, G-code, milling, collision, clearance
-/

@[expose] public section

open Englib.Run Englib.Manufacturing.Cnc
open Englib.Core.Clearance (Tri Pt Prism Tree)

namespace Englib.Cert

/-- A cylinder of a tool (raw). -/
structure CncCylLit where
  /-- Radius. -/
  radius : RatLit
  /-- Height of its bottom above the tip of the tool. -/
  bottom : RatLit
  /-- Height of its top above the tip of the tool. -/
  top : RatLit
  /-- Whether it is the cutting part. -/
  cutting : Option Bool := none
  deriving FromJson, ToJson, Repr

/-- A tool (raw). -/
structure CncToolLit where
  /-- The number that `T` gives. -/
  number : Nat
  /-- Its name, for people. -/
  name : Option String := none
  /-- The cylinders of the tool and of its holder. -/
  cylinders : Array CncCylLit
  deriving FromJson, ToJson, Repr

/-- An obstacle (raw): triangles of the plane between two heights. -/
structure CncObstacleLit where
  /-- Its name. -/
  name : String
  /-- Lowest and highest height. -/
  z : Array RatLit
  /-- The triangles: three corners of two coordinates each. -/
  triangles : Array (Array (Array RatLit))
  /-- Whether it is stock, which the cutting part may enter when it cuts. -/
  stock : Option Bool := none
  deriving FromJson, ToJson, Repr

/-- A work offset (raw). -/
structure CncOffsetLit where
  /-- `"G54"` to `"G59"`. -/
  code : String
  /-- The machine position of the work zero. -/
  «at» : Array RatLit
  deriving FromJson, ToJson, Repr

/-- The travel of the machine (raw). -/
structure CncTravelLit where
  /-- The lowest corner. -/
  min : Array RatLit
  /-- The highest corner. -/
  max : Array RatLit
  deriving FromJson, ToJson, Repr

/-- The limits of the spindle (raw). -/
structure CncSpindleLit where
  /-- The lowest speed when it cuts. -/
  min : RatLit
  /-- The highest speed. -/
  max : RatLit
  deriving FromJson, ToJson, Repr

/-- The machine (raw). -/
structure CncMachineLit where
  /-- Its travel. -/
  travel : CncTravelLit
  /-- The largest feed, millimetres per minute. -/
  maxFeed : RatLit
  /-- Its spindle. -/
  spindle : CncSpindleLit
  /-- The position of `G28`, if the machine has one. -/
  home : Option (Array RatLit) := none
  /-- The position of `G30`, if the machine has one. -/
  home2 : Option (Array RatLit) := none
  /-- How far above the depth reached a peck of `G83` starts again (a parameter of the
  controller). -/
  peckClearance : Option RatLit := none
  /-- How much the radius of an arc may differ between its start and its end (a parameter of the
  controller), in millimetres. Without it, arcs are refused. -/
  arcTolerance : Option RatLit := none
  /-- With cutter compensation on (`G41`, `G42`): the largest distance in the plane between the
  tool axis and the programmed point (the radius offset and what the controller adds at corners),
  in millimetres. Without it, `G41` and `G42` are refused. -/
  cutterCompensationReach : Option RatLit := none
  /-- How its rapid moves go: `"box"` (not known: the default), `"straight"`, or the three axes,
  such as `["z", "x", "y"]`, in the order in which they move one after the other. -/
  rapid : Option Json := none
  deriving FromJson, ToJson

/-- A raw `cnc-program` certificate. -/
structure CncProgramLit where
  /-- Must be `"cnc-program"`. -/
  kind : String
  /-- Must be `"mm"`. -/
  unit : String
  /-- The text of the program. -/
  program : String
  /-- The SHA-256 of the program file, if the certificate should tie itself to that file. -/
  programSha256 : Option String := none
  /-- Where the tool tip is before the first line, in the machine's coordinates. -/
  start : Array RatLit
  /-- The work offsets. -/
  offsets : Array CncOffsetLit
  /-- The machine. -/
  machine : CncMachineLit
  /-- The tools. -/
  tools : Array CncToolLit
  /-- The obstacles. -/
  obstacles : Array CncObstacleLit
  deriving FromJson, ToJson

/-- A verified `cnc-program` certificate. -/
structure VerifiedCncProgram where
  /-- What the program is run on. -/
  cfg : Cfg
  /-- The text of the program. -/
  program : String
  /-- The machine. -/
  M : Machine
  /-- The tools. -/
  tools : List Tool
  /-- The prisms of the solid obstacles of the certificate, in their order. -/
  solid : List Prism
  /-- The prisms of the stock of the certificate, in their order. -/
  stock : List Prism
  /-- The two trees of boxes that the check ran on. -/
  S : Scene
  /-- The moves that the program orders. -/
  moves : Array Move
  /-- **Proof**: the moves are what the program says (`Cnc.parse`). -/
  parsed : parse cfg program = Except.ok moves
  /-- **Proof**: no tool has a negative radius. -/
  toolsGood : toolsOk tools = true
  /-- **Proof**: the tree of solid obstacles holds exactly the prisms of the certificate. -/
  solidIs : S.solid.prisms = solid
  /-- **Proof**: the tree of the stock holds exactly the prisms of the certificate. -/
  stockIs : S.stock.prisms = stock
  /-- **Proof**: in each tree, every box holds what is below it. -/
  treesGood : S.solid.ok = true ∧ S.stock.ok = true
  /-- **Proof**: every move is allowed by the machine and clear of the scene. -/
  ok : checkMoves M tools S moves = true
  /-- The report. -/
  text : String

/-- A length in millimetres as whole micrometres. -/
def cncMicro (what : String) (r : RatLit) : Except String Int :=
  let q := r.toRat * 1000
  if q.den = 1 then .ok q.num
  else .error s!"{what}: more than three decimals (lengths are whole micrometres)"

/-- A whole number (speeds). -/
def cncWhole (what : String) (r : RatLit) : Except String Nat :=
  let q := r.toRat
  if q.den = 1 && 0 ≤ q.num then .ok q.num.toNat
  else .error s!"{what}: expected a whole number of at least 0"

/-- Three coordinates. -/
def cncPoint (what : String) (a : Array RatLit) : Except String P3 := do
  unless a.size == 3 do throw s!"{what}: expected three numbers"
  pure ⟨← cncMicro what a[0]!, ← cncMicro what a[1]!, ← cncMicro what a[2]!⟩

/-- A triangle: three corners of two coordinates. -/
def cncTriangle (what : String) (t : Array (Array RatLit)) : Except String Tri := do
  unless t.size == 3 && t.all (·.size == 2) do throw s!"{what}: a triangle has three corners of \
    two coordinates"
  let corner := fun (i : Nat) => do
    pure (⟨← cncMicro what t[i]![0]!, ← cncMicro what t[i]![1]!⟩ : Pt)
  pure ⟨← corner 0, ← corner 1, ← corner 2⟩

/-- How the rapid moves of the machine go. -/
def cncRapid : Option Json → Except String RapidMode
  | none => pure .box
  | some j =>
    match j.getStr?.toOption with
    | some "box" => pure .box
    | some "straight" => pure .straight
    | some s => throw s!"machine.rapid: \"{s}\" is not \"box\", \"straight\" or a list of axes"
    | none => do
      let a ← j.getArr?
      let names ← a.toList.mapM Json.getStr?
      let axis := fun (s : String) => match s with
        | "x" => some 0
        | "y" => some 1
        | "z" => some 2
        | _ => none
      match names.mapM axis with
      | some [i, j, k] =>
        if i != j && j != k && i != k then pure (.order i j k)
        else throw "machine.rapid: the three axes must be different"
      | _ => throw "machine.rapid: give \"box\", \"straight\" or three axes of x, y and z"

/-- Read the tools. -/
def cncTools (ts : Array CncToolLit) : Except String (List Tool) := do
  let mut out : List Tool := []
  for t in ts do
    if out.any (·.number == t.number) then throw s!"tools: the number {t.number} is given twice"
    let mut cs : List Cyl := []
    for c in t.cylinders do
      let what := s!"tool {t.number}"
      let r ← cncMicro what c.radius
      let lo ← cncMicro what c.bottom
      let hi ← cncMicro what c.top
      unless 0 ≤ r do throw s!"{what}: a negative radius"
      unless lo ≤ hi do throw s!"{what}: a cylinder with its bottom above its top"
      cs := cs ++ [⟨r, lo, hi, c.cutting.getD false⟩]
    out := out ++ [⟨t.number, cs⟩]
  pure out

/-- Read the obstacles. -/
def cncObstacles (os : Array CncObstacleLit) : Except String (Array Named) := do
  let mut out : Array Named := #[]
  for o in os do
    unless o.z.size == 2 do throw s!"{o.name}: z must be two numbers, lowest and highest"
    let lo ← cncMicro o.name o.z[0]!
    let hi ← cncMicro o.name o.z[1]!
    unless lo ≤ hi do throw s!"{o.name}: the lowest height is above the highest"
    let mut ps : List Prism := []
    for t in o.triangles do ps := ps ++ [⟨← cncTriangle o.name t, lo, hi, 0⟩]
    out := out.push ⟨o.name, ps, o.stock.getD false⟩
  pure out

/-- Validate a raw `cnc-program` certificate. -/
def verifyCncProgram (c : CncProgramLit) : Except String VerifiedCncProgram := do
  unless c.kind = "cnc-program" do throw s!"kind: expected \"cnc-program\", got \"{c.kind}\""
  unless c.unit = "mm" do throw "unit: only \"mm\" is read"
  if let some sha := c.programSha256 then
    let got := Englib.Run.Sha256.hex c.program.toUTF8
    unless got == sha.toLower do
      throw s!"the SHA-256 of the program is {got}, not the {sha} that the certificate gives"
  let start ← cncPoint "start" c.start
  let mut offs : List (Nat × P3) := []
  for o in c.offsets do
    let some n := (o.code.drop 1).toNat? | throw s!"offsets: {o.code} is not G54 to G59"
    unless o.code.startsWith "G" && 54 ≤ n && n ≤ 59 do
      throw s!"offsets: {o.code} is not G54 to G59"
    offs := offs ++ [(n, ← cncPoint o.code o.«at»)]
  let home ← c.machine.home.mapM (cncPoint "home")
  let home2 ← c.machine.home2.mapM (cncPoint "home2")
  let peck ← c.machine.peckClearance.mapM (cncMicro "peckClearance")
  let arcTol ← c.machine.arcTolerance.mapM (cncMicro "arcTolerance")
  let compReach ← c.machine.cutterCompensationReach.mapM (cncMicro "cutterCompensationReach")
  let cfg : Cfg := { offsets := offs, start, home, home2, peck, arcTol, compReach }
  match hp : parse cfg c.program with
  | .error e => throw e
  | .ok moves =>
    if moves.isEmpty then throw "the program has no move"
    let lo ← cncPoint "travel min" c.machine.travel.min
    let hi ← cncPoint "travel max" c.machine.travel.max
    unless lo.x ≤ hi.x && lo.y ≤ hi.y && lo.z ≤ hi.z do throw "travel: min is above max"
    let feed ← cncMicro "maxFeed" c.machine.maxFeed
    let smin ← cncWhole "spindle min" c.machine.spindle.min
    let smax ← cncWhole "spindle max" c.machine.spindle.max
    let rapid ← cncRapid c.machine.rapid
    let M : Machine := { lo, hi, maxFeed := feed, minRpm := smin, maxRpm := smax, rapid }
    let tools ← cncTools c.tools
    let named ← cncObstacles c.obstacles
    let solid := (named.toList.filter (!·.stock)).flatMap (·.prisms)
    let stock := (named.toList.filter (·.stock)).flatMap (·.prisms)
    let S : Scene := ⟨Tree.ofList solid.length solid, Tree.ofList stock.length stock⟩
    if h1 : toolsOk tools = true then
      if h2 : S.solid.prisms = solid then
        if h3 : S.stock.prisms = stock then
          if h4 : S.solid.ok = true ∧ S.stock.ok = true then
            if h5 : checkMoves M tools S moves = true then
              let rapid := moves.foldl (fun n m => if m.rapid then n + 1 else n) 0
              pure ⟨cfg, c.program, M, tools, solid, stock, S, moves, hp, h1, h2, h3, h4, h5,
                s!"{moves.size} moves ({rapid} rapid, {moves.size - rapid} cutting) stay in the \
                  travel and clear of {named.size} obstacles ({solid.length + stock.length} \
                  triangles)"⟩
            else throw ((diagnose M tools S named moves).getD "the check failed (a problem in \
              the checker: please report)")
          else throw "a tree of boxes is not in order (a problem in the checker: please report)"
        else throw "the tree of the stock lost a triangle (a problem in the checker: please \
          report)"
      else throw "the tree of the solid obstacles lost a triangle (a problem in the checker: \
        please report)"
    else throw "a tool has a negative radius"

/-- `verifyCncProgram` of a certificate's JSON value. -/
def verifyCncProgramOfJson (j : Json) : Except String VerifiedCncProgram := do
  let c ← fromJson? (α := CncProgramLit) j
  verifyCncProgram c

/-- Parse a JSON string and `verifyCncProgram` it. -/
def verifyCncProgramJson (s : String) : Except String VerifiedCncProgram := do
  let j ← Json.parse s
  verifyCncProgramOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingCncProgram

open Englib.Run Englib.Cert

/-- Checks `cnc-program` certificates. -/
def checkCncProgram : KindCheck := .json fun j => do
  let V ← verifyCncProgramOfJson j
  pure ("moves-clear", s!"  ({V.text}; ",
    ["the machine's travel and limits, the tools and the obstacles are those of the real set-up",
      "the controller reads the program as Englib does: the lines that Englib reads are listed \
        in the page of the kind",
      "the programmed positions are those of the tool tip (tool length compensation is right)",
      "the stock and the finished part are only what is listed as obstacles: nothing is said \
        about what is cut"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cnc-program", check := checkCncProgram }]

end Englib.Cert.Kinds.ManufacturingCncProgram
