/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Manufacturing.CncProgram
public import Englib.Manufacturing.Print.Defs

/-!
# 3D printing program certificates (JSON)

A `print-program` certificate claims that a program for a filament printer stays in the build
volume of the printer and within its limits of speed, flow of plastic and temperature, with the
nozzle hot when it extrudes: at **every point** of every move.

```json
{ "kind": "print-program", "unit": "mm",
  "program": "G21\nG90\nM109 S200\nG28\n...", "programSha256": "…",
  "start": [0, 0, 10], "home": [0, 0, 0],
  "printer": { "volume": { "min": [0, 0, 0], "max": [220, 220, 250] },
               "maxFeed": 12000, "filamentDiameter": 1.75, "maxFlow": 15,
               "maxHotend": 260, "maxBed": 110, "minExtrusionTemp": 180, "maxRetraction": 5 },
  "part": { "bead": { "width": 0.45, "height": 0.2 },
            "head": { "cylinders": [{ "radius": 4, "bottom": 0, "top": 5 },
                                    { "radius": 25, "bottom": 5, "top": 60 }],
                      "travelLift": 0.4 } } }
```

`part` is optional. With it, the checker also draws the beads of plastic that the extruding moves
leave (the box of each, see `PMove.beadPrisms`) and checks the head against what is already there.

Lengths in millimetres (at most three decimals), feeds in millimetres per minute, `maxFlow` in cubic
millimetres per second, temperatures in degrees.

## Main definitions

* `Cert.PrintProgramLit`, `Cert.VerifiedPrintProgram`, `Cert.verifyPrintProgramJson`.

## Main statements

* `Cert.VerifiedPrintProgram.safe` (in `Englib.Cert.Manufacturing.PrintProgram.Meaning`).

## Tags

certificate, JSON, 3D printing, G-code, additive manufacturing
-/

@[expose] public section

open Englib.Run Englib.Manufacturing.Print
open Englib.Manufacturing.Cnc (P3)

namespace Englib.Cert

/-- The build volume of a printer (raw). -/
structure PrintVolumeLit where
  /-- The lowest corner. -/
  min : Array RatLit
  /-- The highest corner. -/
  max : Array RatLit
  deriving FromJson, ToJson

/-- A printer and its firmware (raw). -/
structure PrintPrinterLit where
  /-- Its build volume. -/
  volume : PrintVolumeLit
  /-- The largest feed, millimetres per minute. -/
  maxFeed : RatLit
  /-- The diameter of the filament, millimetres. -/
  filamentDiameter : RatLit
  /-- The largest flow of plastic, cubic millimetres per second. -/
  maxFlow : RatLit
  /-- The highest temperature of the nozzle that the program may ask. -/
  maxHotend : RatLit
  /-- The highest temperature of the bed. -/
  maxBed : RatLit
  /-- The lowest temperature of the nozzle at which the firmware lets it extrude. -/
  minExtrusionTemp : RatLit
  /-- The longest filament that a move may pull back, millimetres. -/
  maxRetraction : RatLit
  deriving FromJson, ToJson

/-- The bead of plastic that a line is taken to be (raw). -/
structure PrintBeadLit where
  /-- The width of the line, millimetres. -/
  width : RatLit
  /-- The height of the line (the layer height), millimetres. -/
  height : RatLit
  deriving FromJson, ToJson

/-- The printing head (raw): what hangs around the nozzle. -/
structure PrintHeadLit where
  /-- The cylinders of the head around the axis of the nozzle: the radius and the heights of the
  bottom and the top above the tip. -/
  cylinders : Array CncCylLit
  /-- How far above the plastic already printed a move that does not extrude stays, millimetres. -/
  travelLift : Option RatLit := none
  deriving FromJson, ToJson

/-- What a line may rest on (raw). -/
structure PrintRestLit where
  /-- The height of the top of the bed, millimetres. -/
  bed : RatLit
  /-- The gap that is accepted between the bottom of a line and what it rests on, millimetres. -/
  tolerance : RatLit
  /-- How far a line may hang over the line below it, measured across, millimetres. -/
  overhang : RatLit
  deriving FromJson, ToJson

/-- What is printed and what moves above it (raw). -/
structure PrintPartLit where
  /-- The bead. -/
  bead : PrintBeadLit
  /-- The head. -/
  head : PrintHeadLit
  /-- What each line must rest on, if that is to be checked. -/
  rest : Option PrintRestLit := none
  deriving FromJson, ToJson

/-- A raw `print-program` certificate. -/
structure PrintProgramLit where
  /-- Must be `"print-program"`. -/
  kind : String
  /-- Must be `"mm"`. -/
  unit : String
  /-- The text of the program. -/
  program : String
  /-- The SHA-256 of the program file, if the certificate should tie itself to that file. -/
  programSha256 : Option String := none
  /-- Where the nozzle is before the first line. -/
  start : Array RatLit
  /-- Where `G28` brings it. -/
  home : Array RatLit
  /-- The printer. -/
  printer : PrintPrinterLit
  /-- The bead and the head, if the head is to be checked against what is already printed. -/
  part : Option PrintPartLit := none
  deriving FromJson, ToJson

/-- A verified `print-program` certificate. -/
structure VerifiedPrintProgram where
  /-- What the program is run on. -/
  cfg : Cfg
  /-- The text of the program. -/
  program : String
  /-- The printer. -/
  M : PMachine
  /-- The diameter of the filament and the flow limit, as given. -/
  d : Rat
  /-- The flow limit, cubic millimetres per second. -/
  q : Rat
  /-- The moves and the changes of temperature that the program orders. -/
  moves : Array PMove
  /-- The changes of temperature. -/
  heats : Array Heat
  /-- **Proof**: they are what the program says (`Print.parse`). -/
  parsed : parse cfg program = Except.ok (moves, heats)
  /-- **Proof**: the limit on `dE · feed / length` is the flow limit, with `π` taken as `3.15`. -/
  flowF : (M.flowF : Rat) * (63 / 20 * d * d / 4) ≤ 60000000 * q
  /-- The bead and the head, if they are checked. -/
  part : Option (Bead × Head)
  /-- What each line must rest on, if that is checked. -/
  rest : Option Rest
  /-- **Proof**: every line rests on the bed or on the lines below it. -/
  restOk : ∀ r p, rest = some r → part = some p → checkRest p.1 r moves = true
  /-- **Proof**: the cylinders of the head have no negative radius, the section of the filament
  is at most `area`, and every bead fits and the head is clear of the material printed before. -/
  partOk : ∀ p, part = some p → (∀ c ∈ p.2.cyls, 0 ≤ c.r) ∧
    (63 / 20 * d * d / 4) * 1000000 ≤ (p.1.area : Rat) ∧ checkPart p.1 p.2 moves = true
  /-- **Proof**: the limit on `dE · feed / length` is not negative. -/
  flowNonneg : 0 ≤ M.flowF
  /-- **Proof**: every move and every temperature is within the limits. -/
  ok : checkPrint M moves heats = true
  /-- The report. -/
  text : String

/-- The printer, from its raw form. -/
def printMachine (p : PrintPrinterLit) : Except String (PMachine × Rat × Rat) := do
  let lo ← cncPoint "volume min" p.volume.min
  let hi ← cncPoint "volume max" p.volume.max
  unless lo.x ≤ hi.x && lo.y ≤ hi.y && lo.z ≤ hi.z do throw "volume: min is above max"
  let feed ← cncMicro "maxFeed" p.maxFeed
  let d := p.filamentDiameter.toRat
  let q := p.maxFlow.toRat
  unless 0 < d && 0 < q do throw "filamentDiameter and maxFlow must be positive"
  let area : Rat := 63 / 20 * d * d / 4
  let flowF : Int := (60000000 * q / area).floor
  let temp := fun (what : String) (r : RatLit) => cncWhole what r
  let hot ← temp "maxHotend" p.maxHotend
  let bed ← temp "maxBed" p.maxBed
  let minE ← temp "minExtrusionTemp" p.minExtrusionTemp
  let ret := p.maxRetraction.toRat * 1000000
  unless ret.den = 1 && 0 ≤ ret.num do
    throw "maxRetraction: at most six decimals, not negative"
  pure (⟨lo, hi, feed, flowF, hot, bed, minE, ret.num⟩, d, q)

/-- The bead and the head, from their raw form. -/
def printPart (d : Rat) (p : PrintPartLit) : Except String (Bead × Head) := do
  let w ← cncMicro "bead width" p.bead.width
  let h ← cncMicro "bead height" p.bead.height
  unless 0 < w && 0 < h do throw "the width and the height of the bead must be positive"
  let area : Int := ((63 / 20 * d * d / 4) * 1000000).ceil
  let mut cs : List Englib.Manufacturing.Cnc.Cyl := []
  for c in p.head.cylinders do
    let r ← cncMicro "head" c.radius
    let lo ← cncMicro "head" c.bottom
    let hi ← cncMicro "head" c.top
    unless 0 ≤ r do throw "head: a negative radius"
    unless lo ≤ hi do throw "head: a cylinder with its bottom above its top"
    cs := cs ++ [⟨r, lo, hi, false⟩]
  let lift ← match p.head.travelLift with
    | some l => cncMicro "travelLift" l
    | none => pure 0
  unless 0 ≤ lift do throw "travelLift must not be negative"
  pure (⟨w, h, area⟩, ⟨cs, lift⟩)

/-- What a line rests on, from its raw form. -/
def printRest (r : PrintRestLit) : Except String Rest := do
  let bed ← cncMicro "bed" r.bed
  let tol ← cncMicro "tolerance" r.tolerance
  let overhang ← cncMicro "overhang" r.overhang
  unless 0 ≤ tol && 0 ≤ overhang do throw "tolerance and overhang must not be negative"
  pure ⟨bed, tol, overhang⟩

/-- Validate a raw `print-program` certificate. -/
def verifyPrintProgram (c : PrintProgramLit) : Except String VerifiedPrintProgram := do
  unless c.kind = "print-program" do throw s!"kind: expected \"print-program\", got \"{c.kind}\""
  unless c.unit = "mm" do throw "unit: only \"mm\" is read"
  if let some sha := c.programSha256 then
    let got := Englib.Run.Sha256.hex c.program.toUTF8
    unless got == sha.toLower do
      throw s!"the SHA-256 of the program is {got}, not the {sha} that the certificate gives"
  let cfg : Cfg := ⟨← cncPoint "start" c.start, ← cncPoint "home" c.home⟩
  let (M, d, q) ← printMachine c.printer
  match hp : parse cfg c.program with
  | .error e => throw e
  | .ok (moves, heats) =>
    if moves.isEmpty then throw "the program has no move"
    if h1 : (M.flowF : Rat) * (63 / 20 * d * d / 4) ≤ 60000000 * q then
      if h0 : 0 ≤ M.flowF then
        if h2 : checkPrint M moves heats = true then
          let extruding := moves.foldl (fun n m => if 0 < m.dE then n + 1 else n) 0
          let base := s!"{moves.size} moves ({extruding} that extrude) stay in the build volume, \
            within the limits of feed, flow and temperature, and extrude only with the nozzle hot"
          match c.part with
          | none =>
            pure ⟨cfg, c.program, M, d, q, moves, heats, hp, h1, none, none,
              fun _ _ h => by simp at h, fun _ h => by simp at h, h0, h2, base⟩
          | some pl =>
            let p ← printPart d pl
            let rs ← pl.rest.mapM printRest
            if hr : ∀ c ∈ p.2.cyls, 0 ≤ c.r then
              if ha : (63 / 20 * d * d / 4) * 1000000 ≤ (p.1.area : Rat) then
                if hc : checkPart p.1 p.2 moves = true then
                  if hrest : ∀ r, rs = some r → checkRest p.1 r moves = true then
                    let more := if rs.isSome then "; every line rests on the bed or on the lines \
                      below it" else ""
                    pure ⟨cfg, c.program, M, d, q, moves, heats, hp, h1, some p, rs,
                      fun r p' hr' hp' => by
                        obtain rfl : p = p' := by simpa using hp'
                        exact hrest r hr',
                      fun p' hp' => by
                        obtain rfl : p = p' := by simpa using hp'
                        exact ⟨hr, ha, hc⟩,
                      h0, h2,
                      s!"{base}; the plastic of each move fits in a bead of the stated width and \
                        height, and the head stays clear of the material already printed{more}"⟩
                  else throw (match rs with
                    | some r => (diagnoseRest p.1 r moves).getD "the check of the lines that \
                        rest failed (a problem in the checker: please report)"
                    | none => "a problem in the checker: please report")
                else throw ((diagnosePart p.1 p.2 moves).getD "the check of the part failed (a \
                  problem in the checker: please report)")
              else throw "the section of the filament is not bounded (a problem in the checker)"
            else throw "head: a negative radius"
        else throw ((diagnose M moves heats).getD "the check failed (a problem in the checker: \
          please report)")
      else throw "the flow limit is negative (a problem in the checker)"
    else throw "the flow limit is too large for the filament (a problem in the checker)"

/-- `verifyPrintProgram` of a certificate's JSON value. -/
def verifyPrintProgramOfJson (j : Json) : Except String VerifiedPrintProgram := do
  let c ← fromJson? (α := PrintProgramLit) j
  verifyPrintProgram c

/-- Parse a JSON string and `verifyPrintProgram` it. -/
def verifyPrintProgramJson (s : String) : Except String VerifiedPrintProgram := do
  let j ← Json.parse s
  verifyPrintProgramOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingPrintProgram

open Englib.Run Englib.Cert

/-- Checks `print-program` certificates. -/
def checkPrintProgram : KindCheck := .json fun j => do
  let V ← verifyPrintProgramOfJson j
  pure ("moves-within-limits", s!"  ({V.text}; ",
    (["the printer's volume and limits, and the filament, are those of the real printer",
      "the firmware reads the program as Englib does: the lines that Englib reads are listed in \
        the page of the kind",
      "a wait for the temperature (M109) means that the nozzle is at that temperature"] ++
    (if V.part.isSome then
      ["the plastic of a line lies within the box of its path, widened by half the stated width, \
        and as high as the stated bead below the nozzle",
       "the cylinders of the head are those of the real head, and nothing hangs lower or wider",
       "nothing is said about the support of each layer, or the quality"]
    else
      ["nothing is said about the part: the nozzle against the material already printed, the \
        support of each layer, or the quality"])))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "print-program", check := checkPrintProgram }]

end Englib.Cert.Kinds.ManufacturingPrintProgram
