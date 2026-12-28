/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: the reading of a CNC program

Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`.
-/

open Englib.Manufacturing.Cnc

/-- The machine of the tests: work zero at `(100, 50, 0)` mm; the tool starts at z = 50 mm. -/
def cfg : Cfg :=
  { offsets := [(54, ⟨100000, 50000, 0⟩)], start := ⟨0, 0, 50000⟩, home := some ⟨0, 0, 300000⟩,
    peck := some 1000 }

/-- The moves of a program, as (line, rapid, from, to, feed, rpm), or the error. -/
def run (s : String) : Except String (List (Nat × Bool × P3 × P3 × Int × Nat)) :=
  (parse cfg s).map fun a => a.toList.map fun m => (m.line, m.rapid, m.a, m.b, m.feed, m.rpm)

/- A rapid move and a cutting move, in the work coordinates of G54, with decimals. -/
#guard (run "G21 G90 G54\nG0 X10 Y5.5\nG1 Z-1.25 F300 S8000 M3\n").toOption ==
  some [(2, true, ⟨0, 0, 50000⟩, ⟨110000, 55500, 50000⟩, 0, 0),
    (3, false, ⟨110000, 55500, 50000⟩, ⟨110000, 55500, -1250⟩, 300000, 8000)]

/- Relative moves, comments, line numbers, a program number and lines that are only comments. -/
#guard (run "%\nO1234 (the part)\nN10 G21 G91 G54\n; nothing\nG0 X1 Z-10 ; down\n\
    G1 Y2 F100\nM30\nG0 X5").toOption ==
  some [(5, true, ⟨0, 0, 50000⟩, ⟨1000, 0, 40000⟩, 0, 0),
    (6, false, ⟨1000, 0, 40000⟩, ⟨1000, 2000, 40000⟩, 100000, 0)]

/- A move that goes nowhere is not a move; an axis may be left out. -/
#guard (run "G21 G90 G54 G0 X-100 Y-50 Z50\nG0 X-100\nG0 Y0").toOption ==
  some [(3, true, ⟨0, 0, 50000⟩, ⟨0, 50000, 50000⟩, 0, 0)]

/- Tools: T and M6. -/
#guard (parse cfg "G21 G54 G0 X1\nT3 M6\nG0 X2").toOption.map (·.map (·.tool)) == some #[0, 3]

/-- Whether a program is refused, and on which line. -/
def refused (s : String) : Option String := match parse cfg s with
  | .error e => some e
  | .ok _ => none

/- Everything that is not in the subset is refused, with its line. -/
#guard refused "G21\nG2 X1 Y1 I1 J0" ==
  some "line 2: G2 is not in the subset (arcs, cutter compensation and the other canned \
  cycles are not read yet)"
#guard refused "G20\nG0 X1" == some "line 1: G20 (inches) is not in the subset: write the program \
  in millimetres, G21"
#guard refused "G0 X1" == some "line 1: a motion before G21: the unit is not known"
#guard refused "G21\nG1 X1 Y1" == some "line 2: a cutting move before any feed (F)"
#guard refused "G21\nG1 X1 F100\nG0 X1.0005" ==
  some "line 3: X1.0005 is not a number with at most 3 decimals"
#guard refused "G21\nG0 X1 A5" == some "line 2: the word A5 is not in the subset"
#guard refused "G21\nG55 G0 X1" == some "line 2: G55: the certificate gives no offset for it"
#guard refused "G21\nM3 G0 X1" == some "line 2: the spindle turns (M3 or M4) without a speed (S)"
#guard refused "G21\nG0 X1 (open" == some "line 2: a comment ( is not closed"
#guard refused "G21\nM6" == some "line 2: M6 without a tool (T)"
#guard refused "G21\nG0 G1 X1" == some "line 2: two motion codes (G0, G1, G81 ...) on one line"
#guard (refused "G21\nG0 X1.500000") == none

open Englib.Core.Clearance in
/-- A prism of the tests: a unit square on a base `n`, between heights 0 and 5, as two triangles. -/
def prismsAt (n : Int) : List Prism :=
  [⟨⟨⟨n, 0⟩, ⟨n + 1, 0⟩, ⟨n + 1, 1⟩⟩, 0, 5⟩, ⟨⟨⟨n, 0⟩, ⟨n + 1, 1⟩, ⟨n, 1⟩⟩, 0, 5⟩]

open Englib.Core.Clearance in
/- The tree built from a list holds exactly that list, in order, and its boxes are in order. -/
#guard (Tree.ofList 7 ((List.range 7).flatMap (prismsAt ·))).prisms ==
  (List.range 7).flatMap (prismsAt ·)
open Englib.Core.Clearance in
#guard (Tree.ofList 14 ((List.range 7).flatMap (prismsAt ·))).ok

open Englib.Core.Clearance in
/- A move beside a row of prisms: 3 units away is clear for a radius of 2, 1 unit away is not; a
move above them is clear, whatever the radius. -/
#guard (Tree.ofList 14 (prismsAt 0)).clear ⟨-3, 0⟩ ⟨-3, 1⟩ 2 0 5 &&
  !(Tree.ofList 14 (prismsAt 0)).clear ⟨-1, 0⟩ ⟨-1, 1⟩ 2 0 5 &&
  (Tree.ofList 14 (prismsAt 0)).clear ⟨0, 0⟩ ⟨1, 1⟩ 100 6 9

/-- The moves as (rapid, from, to) with the heights, in millimetres, to keep the tests short. -/
def route (s : String) : Option (List (Bool × (Int × Int × Int) × (Int × Int × Int))) :=
  (parse cfg s).toOption.map fun a => a.toList.map fun m =>
    (m.rapid, (m.a.x / 1000, m.a.y / 1000, m.a.z / 1000),
      (m.b.x / 1000, m.b.y / 1000, m.b.z / 1000))

/- A drilling cycle `G81`, with the tool going back to where it began (`G98`): two holes, each
with a rapid move above the hole, a rapid move to the plane R, a cutting move to the depth, and a
rapid move back. Offsets of G54 are added: the first hole is at (110, 55). -/
#guard route "G21 G90 G54 G98\nM3 S1000\nG81 X10 Y5 Z-5 R2 F100\nX20\nG80" == some
  [(true, (0, 0, 50), (110, 55, 50)), (true, (110, 55, 50), (110, 55, 2)),
   (false, (110, 55, 2), (110, 55, -5)), (true, (110, 55, -5), (110, 55, 50)),
   (true, (110, 55, 50), (120, 55, 50)), (true, (120, 55, 50), (120, 55, 2)),
   (false, (120, 55, 2), (120, 55, -5)), (true, (120, 55, -5), (120, 55, 50))]

/- With `G99` the tool goes back to the plane R only: 7 moves for the two holes, and the second
hole is reached at the height R. -/
#guard (route "G21 G90 G54 G99\nM3 S1000\nG81 X10 Y5 Z-5 R2 F100\nX20\nG80").map (·.length) ==
  some 7

/- A peck cycle `G83`: Q = 2 mm, restart 1 mm above the depth reached, down to -5: the feed moves
end at 0, -2, -4 and -5 mm; the moves back into the hole are marked. -/
#guard ((parse cfg "G21 G90 G54\nM3 S1000\nG83 X10 Y5 Z-5 R2 Q2 F100").toOption.map fun a =>
  (a.size, (a.toList.filter (·.rapid == false)).map (·.b.z), (a.toList.filter (·.inCut)).length)) ==
  some (13, [0, -2000, -4000, -5000], 3)

/- `G28` goes through the point given, then to the home of the axes named: `G91 G28 Z0` goes up
to the home height. `G53` is a move in the machine's coordinates. `G4` is a time. -/
#guard route "G21 G91 G28 Z0" == some [(true, (0, 0, 50), (0, 0, 300))]
#guard route "G21 G90 G53 G0 Z0" == some [(true, (0, 0, 50), (0, 0, 0))]
#guard route "G21 G4 X2\nG4 P500" == some []

/- Refused: a cycle without its data, in relative mode, a home that the certificate does not
give, R or P outside a cycle. -/
#guard refused "G21 G90 G54\nM3 S1000\nG81 X1 R2 F100" ==
  some "line 3: a canned cycle without a depth (Z)"
#guard refused "G21 G90 G54\nM3 S1000\nG83 X1 Z-3 R2 F100" ==
  some "line 3: G83 needs the depth of a peck (Q)"
#guard refused "G21 G91 G54\nG81 X1 Z-3 R2 F100" ==
  some "line 2: canned cycles are read with absolute coordinates (G90) only"
#guard refused "G21 G90\nG30 Z0" ==
  some "line 2: G30: the certificate gives no home position"
#guard refused "G21 G90\nG0 X1 R3" ==
  some "line 2: R and Q are read only in a canned cycle"
