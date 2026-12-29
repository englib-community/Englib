/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: the reading of a 3D printing program

Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`.
-/

open Englib.Manufacturing.Print
open Englib.Manufacturing.Cnc (P3)

/-- The printer of the tests: it starts at (0, 0, 10) mm and goes home to (0, 0, 0). -/
def pcfg : Cfg := ⟨⟨0, 0, 10000⟩, ⟨0, 0, 0⟩⟩

/-- A short start and a line: heat, home, one layer of 0.2 mm, a line of 10 mm, a retraction. -/
def sample : String :=
  "G21\nG90\nM82\nM140 S60\nM104 S200\nM190 S60\nM109 S200\nG28\nG92 E0\n\
   G1 Z0.2 F600\nG1 X10 Y0 E0.5 F1200\nM83\nG1 E-0.8 F2400\nG1 X0 F6000\nM104 S0\nM30\n"

/-- The moves as (from, to, feed, dE, hot) in whole units, the heats as (bed, value). -/
def view (s : String) : Option (
    List ((Int × Int × Int) × (Int × Int × Int) × Int × Int × Int × Int × Int) ×
    List (Bool × Int)) :=
  (parse pcfg s).toOption.map fun r =>
    (r.1.toList.map fun m =>
      ((m.a.x, m.a.y, m.a.z), (m.b.x, m.b.y, m.b.z), m.feed, m.dE, m.dNet, m.ret, m.hot),
      r.2.toList.map fun h => (h.bed, h.value))

#guard view sample == some
  ([((0, 0, 10000), (0, 0, 0), 0, 0, 0, 0, 200), ((0, 0, 0), (0, 0, 200), 600000, 0, 0, 0, 200),
    ((0, 0, 200), (10000, 0, 200), 1200000, 500000, 500000, 0, 200),
    ((10000, 0, 200), (10000, 0, 200), 2400000, -800000, 0, 800000, 200),
    ((10000, 0, 200), (0, 0, 200), 6000000, 0, 0, 800000, 200)],
   [(true, 60), (false, 200), (true, 60), (false, 200), (false, 0)])

/-- Whether a program is refused, and on which line. -/
def refused (s : String) : Option String := match parse pcfg s with
  | .error e => some e
  | .ok _ => none

#guard refused "G21\nG1 X1 F100\nG2 X2 Y2 I1 J0" ==
  some "line 3: G2 is not in the subset (arcs, bed levelling and firmware retraction are not read \
    yet)"
#guard refused "G1 X1 F100" == some "line 1: a motion before G21: the unit is not known"
#guard refused "G21\nG1 X1" == some "line 2: a motion before any feed (F)"
#guard refused "G21\nM104" == some "line 2: M104 needs its temperature (S)"
#guard refused "G21\nM220 S50" ==
  some "line 2: M220 is not in the subset (M220 and M221 change the speed and the flow)"
#guard refused "G21\nG92 X0" == some "line 2: G92 is read for E only"
#guard refused "G21\nG28 X0" == some "line 2: G28 is read without axes: it goes home on all of them"
#guard refused "G21\nM190 S60\nG1 X1 E1 F100\nG28" ==
  some "line 4: G28 after something was extruded is not read"
#guard refused "G21\nG1 X1.0005 F100" ==
  some "line 2: X1.0005 is not a number with at most 3 decimals"

/-- The printer of the tests: a volume of 200 mm, 100 mm/s of feed, 15 mm³/s of flow (a filament of
1.75 mm: `6·10⁷ · 15 / 2.41 = 373 000 000`, rounded down), 260 °C at most for the nozzle, 110 for
the bed, no extrusion under 180 °C, a retraction of 5 mm at most. -/
def pm : PMachine :=
  ⟨⟨0, 0, 0⟩, ⟨200000, 200000, 200000⟩, 6000000, 373000000, 260, 110, 180, 5000000⟩

def verdict (s : String) : Bool := match parse pcfg s with
  | .ok r => checkPrint pm r.1 r.2
  | .error _ => false

#guard verdict sample
/- Too fast, out of the volume, extrusion before the wait for the temperature, too much heat. -/
#guard !verdict (sample.replace "X10 Y0 E0.5 F1200" "X10 Y0 E0.5 F7000")
#guard !verdict (sample.replace "X10 Y0 E0.5" "X210 Y0 E0.5")
#guard !verdict (sample.replace "M109 S200" "M104 S200")
#guard !verdict (sample.replace "M104 S200\nM190" "M104 S300\nM190")
#guard !verdict (sample.replace "E-0.8" "E-6")
/- Putting back the filament that was pulled back is no flow; putting back more is. -/
#guard verdict (sample.replace "G1 X0 F6000" "G1 E0.8 F6000\nG1 X0 F6000")
#guard !verdict (sample.replace "G1 X0 F6000" "G1 E2.8 F6000\nG1 X0 F6000")
/- A flow too high: 10 mm of path with 5 mm of filament at 100 mm/s. -/
#guard !verdict (sample.replace "X10 Y0 E0.5 F1200" "X10 Y0 E9.0 F6000")

/- The cover of the unit interval: the pieces must meet and reach both ends. -/
open Englib.Manufacturing.Print in
#guard coversUnit [((0, 1), (1, 2)), ((1, 3), (1, 1))]
open Englib.Manufacturing.Print in
#guard !coversUnit [((0, 1), (1, 3)), ((1, 2), (1, 1))]
open Englib.Manufacturing.Print in
#guard !coversUnit [((0, 1), (9, 10))]
open Englib.Manufacturing.Print in
#guard !coversUnit ([] : List (Frac × Frac))
/- A rectangle of half-width 1 round the segment from (0, 0) to (10, 0) holds the line
from (2, 1) to (6, 1) whole, and half of the line from (5, 0) to (15, 0). -/
open Englib.Manufacturing.Print in
#guard rectCover ⟨2, 1⟩ ⟨6, 1⟩ ⟨0, 0⟩ ⟨10, 0⟩ 1 == some ((0, 1), (1, 1))
open Englib.Manufacturing.Print in
#guard (rectCover ⟨5, 0⟩ ⟨15, 0⟩ ⟨0, 0⟩ ⟨10, 0⟩ 1).map (fun r => r.2.1 * 2 == r.2.2) == some true
open Englib.Manufacturing.Print in
#guard (rectCover ⟨2, 3⟩ ⟨6, 3⟩ ⟨0, 0⟩ ⟨10, 0⟩ 1).isNone
