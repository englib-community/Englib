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
    peck := some 1000, arcTol := some 10 }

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
#guard refused "G21\nG88" ==
  some "line 2: G88 is not in the subset (the cycles G77, G88 and others, and the codes of other \
  machines, are not read)"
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
  [⟨⟨⟨n, 0⟩, ⟨n + 1, 0⟩, ⟨n + 1, 1⟩⟩, 0, 5, 0⟩, ⟨⟨⟨n, 0⟩, ⟨n + 1, 1⟩, ⟨n, 1⟩⟩, 0, 5, 0⟩]

open Englib.Core.Clearance in
/- The tree built from a list holds exactly that list, in order, and its boxes are in order. -/
#guard (Tree.ofList 7 ((List.range 7).flatMap (prismsAt ·))).prisms ==
  (List.range 7).flatMap (prismsAt ·)
open Englib.Core.Clearance in
#guard (Tree.ofList 14 ((List.range 7).flatMap (prismsAt ·))).ok

open Englib.Core.Clearance in
/- A move beside a row of prisms: 3 units away is clear for a radius of 2, 1 unit away is not; a
move above them is clear, whatever the radius. -/
#guard (Tree.ofList 14 (prismsAt 0)).clear ⟨-3, 0⟩ ⟨-3, 1⟩ 2 0 5 1 &&
  !(Tree.ofList 14 (prismsAt 0)).clear ⟨-1, 0⟩ ⟨-1, 1⟩ 2 0 5 1 &&
  (Tree.ofList 14 (prismsAt 0)).clear ⟨0, 0⟩ ⟨1, 1⟩ 100 6 9 1 &&
  -- touching from above or below is allowed, and what is not yet there does not count
  (Tree.ofList 14 (prismsAt 0)).clear ⟨0, 0⟩ ⟨1, 1⟩ 100 5 9 1 &&
  (Tree.ofList 14 (prismsAt 0)).clear ⟨0, 0⟩ ⟨1, 1⟩ 100 (-3) 0 1 &&
  !(Tree.ofList 14 (prismsAt 0)).clear ⟨0, 0⟩ ⟨1, 1⟩ 100 4 9 1 &&
  (Tree.ofList 14 (prismsAt 0)).clear ⟨0, 0⟩ ⟨1, 1⟩ 100 0 9 0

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

open Englib.Core.Clearance in
/- Which cones cover the sweep counter-clockwise from `s` to `e`: a quarter turn from the x axis to
the y axis is one cone; a half turn two; a whole turn four; three quarters from 90° round to 0°
three; and 45° to 135° two. -/
#guard (sectorChain ⟨100, 0⟩ ⟨0, 100⟩).length == 1 &&
  (sectorChain ⟨100, 0⟩ ⟨-100, 0⟩).length == 2 &&
  (sectorChain ⟨100, 0⟩ ⟨100, 0⟩).length == 4 &&
  (sectorChain ⟨0, 100⟩ ⟨100, 0⟩).length == 3 &&
  (sectorChain ⟨100, 100⟩ ⟨-100, 100⟩).length == 2 &&
  (sectorChain ⟨100, 10⟩ ⟨100, 20⟩).length == 1 &&
  (sectorChain ⟨100, 10⟩ ⟨100, 5⟩).length == 5

open Englib.Core.Clearance in
/- The cones start at `s`, follow each other, and end at `e`. -/
#guard (sectorChain ⟨100, 10⟩ ⟨100, 5⟩).head?.map (·.1) == some ⟨100, 10⟩ &&
  (sectorChain ⟨100, 10⟩ ⟨100, 5⟩).getLast?.map (·.2) == some ⟨100, 5⟩ &&
  (let c := sectorChain ⟨-70, 30⟩ ⟨20, -90⟩; (c.zip c.tail).all fun p => p.1.2 == p.2.1)

open Englib.Core.Clearance in
/- The whole numbers that bound a square root. -/
#guard isqrtUp 0 * isqrtUp 0 >= 0 && isqrtUp 10 == 4 && isqrtUp 16 == 4 && isqrtUp 17 == 5 &&
  isqrtDown 10 == 3 && isqrtDown 16 == 4 && isqrtDown 17 == 4 && isqrtDown 0 == 0

open Englib.Core.Clearance in
/- A piece of a quarter of a circle of radius 100 around the origin: the trapezoid with the corners
(100, 0), (142, 0), (0, 142) and (0, 100), each times the common denominator; the middle of the
arc, (70.7, 70.7), is inside it, between the lines x + y = 100 and x + y = 142. -/
#guard match coneQuad ⟨0, 0⟩ 100 100 ⟨100, 0⟩ ⟨0, 100⟩ with
  | some q => 0 < q.d && q.x0 == 100 * q.d && q.x1 == 142 * q.d && q.y1 == 0 &&
      q.y2 == 142 * q.d && q.x2 == 0 && q.x3 == 0 && q.y3 == 100 * q.d
  | none => false

/- Arcs: a quarter of a circle of radius 10 mm counter-clockwise (`G3`) from (10, 0) to (0, 10)
around the origin of the work (the centre is at `I-10`, `J0` from the start), and clockwise
(`G2`) back; a whole circle without X and Y. The moves have an arc with its centre in machine
coordinates (the offset of G54 is (100, 50)). -/
def arcs (s : String) : Option (List (Bool × Int × Int × Bool)) :=
  (parse cfg s).toOption.map fun a => a.toList.map fun m =>
    ((m.arc.map (·.ccw)).getD false, m.arc.map (·.c.x) |>.getD 0, (m.arc.map (·.c.y)).getD 0,
      m.arc.isSome)

#guard arcs "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X0 Y10 I-10 J0 F100" ==
  some [(false, 0, 0, false), (true, 100000, 50000, true)]
#guard arcs "G21 G90 G54 M3 S1000\nG0 X0 Y10 Z0\nG2 X10 Y0 I0 J-10 F100" ==
  some [(false, 0, 0, false), (false, 100000, 50000, true)]
#guard (arcs "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 I-10 J0 F100").map (·.length) == some 2
#guard (arcs "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 I-10 F100\nX0 Y10 I-10 J0").map (·.length) ==
  some 3

/- Arcs are refused when they are not read: the form with a radius, a missing tolerance, ends that
are not on a circle, K, and I or J with a straight move. -/
#guard refused "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X0 Y10 F100" ==
  some "line 3: an arc without the centre (I J, I K or J K)"
#guard refused "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X0 Y12 I-10 J0 F100" ==
  some "line 3: the end of the arc is not on the circle of its start: the two radii differ by \
    about 2000 micrometres, more than the tolerance"
#guard refused "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X0 Y10 I-10 K1 F100" ==
  some "line 3: K in this plane of the arc (G17: I J, G18: I K, G19: J K)"
#guard refused "G21 G90 G54 M3 S1000\nG1 X10 Y0 F100 I3" ==
  some "line 2: I, J and K are read only with G2 or G3"

/- The radius form: from (10, 0) to (0, 10) of the work, counter-clockwise, `R10` is the shorter arc
with its centre at the work origin, (100, 50) of the machine; `R-10` is the longer one, with its
centre on the other side of the chord. A clockwise arc has its centre on the other side again. -/
#guard ((parse cfg "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X0 Y10 R10 F100").toOption.map fun a =>
  a.toList.map fun m => m.arc.map fun r => (r.c.x, r.c.y, r.ccw, r.pad)) ==
  some [none, some (100000, 50000, true, rFormPad)]
#guard ((parse cfg "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X0 Y10 R-10 F100").toOption.map fun a =>
  a.toList.map fun m => m.arc.map fun r => (r.c.x, r.c.y)) ==
  some [none, some (110000, 60000)]
#guard ((parse cfg "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG2 X0 Y10 R10 F100").toOption.map fun a =>
  a.toList.map fun m => m.arc.map fun r => (r.c.x, r.c.y, r.ccw)) ==
  some [none, some (110000, 60000, false)]
/- An arc of 180 degrees: the chord is a diameter, the radius is half of it. -/
#guard ((parse cfg "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X-10 Y0 R10 F100").toOption.map fun a =>
  a.toList.map fun m => m.arc.map fun r => (r.c.x, r.c.y)) ==
  some [none, some (100000, 50000)]
#guard refused "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X-10 Y0 R9 F100" ==
  some "line 3: the radius R is less than half the chord"
#guard refused "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 R10 F100" ==
  some "line 3: an arc with R needs a different end (a whole circle needs the centre)"
#guard refused "G21 G90 G54 M3 S1000\nG0 X10 Y0 Z0\nG3 X0 Y10 R10 I-10 F100" ==
  some "line 3: an arc with both R and an offset of the centre"

/- The other cycles: `G73` retracts a little in the hole, tapping and boring (`G84 G85 G89`) come
out at the feed, `G86` comes out in a rapid move. -/
#guard ((parse cfg "G21 G90 G54\nM3 S1000\nG73 X10 Y5 Z-5 R2 Q2 F100").toOption.map fun a =>
  a.toList.map fun m => (m.rapid, m.a.z, m.b.z)) ==
  some [(true, 50000, 50000), (true, 50000, 2000), (false, 2000, 0), (true, 0, 1000),
    (false, 1000, -2000), (true, -2000, -1000), (false, -1000, -4000), (true, -4000, -3000),
    (false, -3000, -5000), (true, -5000, 50000)]
#guard ((parse cfg "G21 G90 G54\nM3 S1000\nG85 X10 Y5 Z-5 R2 F100").toOption.map fun a =>
  a.toList.map fun m => (m.rapid, m.a.z, m.b.z)) ==
  some [(true, 50000, 50000), (true, 50000, 2000), (false, 2000, -5000), (false, -5000, 2000),
    (true, 2000, 50000)]
#guard (parse cfg "G21 G90 G54\nM3 S1000\nG86 X10 Y5 Z-5 R2 F100").toOption.map (·.size) == some 4
#guard (parse cfg "G21 G90 G54\nM3 S1000\nG84 X10 Y5 Z-5 R2 F100").toOption.map (·.size) == some 5

/- Cutter compensation: refused without a reach in the certificate, and then the moves carry it. -/
#guard refused "G21 G90 G54\nG40 D1" == some "line 2: D is read only with G41 or G42"
#guard refused "G21 G90 G54\nG41 D1" ==
  some "line 2: G41: the certificate gives no reach for cutter compensation (the largest distance \
    between the tool axis and the programmed point)"
#guard ((parse { cfg with compReach := some 4000 }
    "G21 G90 G54 M3 S1000\nG0 X1\nG41 D1\nG1 X5 F100\nG40\nG1 X9").toOption.map fun a =>
  a.toList.map (·.grow)) == some [0, 4000, 0]

/- G92: the tool is where the coordinates say; the old offset is not used for the axes given. -/
#guard (run "G21 G54 G0 X10\nG92 X0\nG0 X5 Y1").toOption ==
  some [(1, true, ⟨0, 0, 50000⟩, ⟨110000, 0, 50000⟩, 0, 0),
    (3, true, ⟨110000, 0, 50000⟩, ⟨115000, 51000, 50000⟩, 0, 0)]
#guard refused "G21\nG92 X0\nG55 X1" == some "line 3: G55 after G92: controllers differ on whether \
  the shift of G92 stays"
#guard refused "G21\nG92" ==
  some "line 2: G92 needs the coordinates that the tool has now (for example G92 X0 Y0)"
/- A subprogram, called with M98 (twice with L2), after the end of the main program. -/
#guard (run "G21 G91 G54\nM98 P100 L2\nG0 Z1\nM30\nO100\nG0 X1\nG0 Y2\nM99\n").toOption ==
  some [(6, true, ⟨0, 0, 50000⟩, ⟨1000, 0, 50000⟩, 0, 0),
    (7, true, ⟨1000, 0, 50000⟩, ⟨1000, 2000, 50000⟩, 0, 0),
    (6, true, ⟨1000, 2000, 50000⟩, ⟨2000, 2000, 50000⟩, 0, 0),
    (7, true, ⟨2000, 2000, 50000⟩, ⟨2000, 4000, 50000⟩, 0, 0),
    (3, true, ⟨2000, 4000, 50000⟩, ⟨2000, 4000, 51000⟩, 0, 0)]
#guard refused "G21\nM98 P5\nM30" ==
  some "line 2: M98 P5: no subprogram with this number after the end of the program"
#guard refused "G21\nM98 P1\nM30\nO1\nM98 P1\nM99" ==
  some "line 5: subprograms call each other too deep"
#guard refused "G21\nM98 P1 X5\nM30\nO1\nM99" ==
  some "line 2: M98 with the word X5: a call has only P (the number) and L (how many times)"
#guard refused "G21\nM99" == some "line 2: M99 outside the end of a subprogram"
#guard refused "G21\nM30\nO1\nG0 X1" == some "line 4: a subprogram without its M99"
/- G74, left-hand tapping: in and out at the feed, as G84. -/
#guard (run "G21 G54 G0 X1 Z10\nG1 F100 S500 M4\nG74 X2 Y2 Z-5 R2\nG80").toOption.map (·.length) ==
  some 6

/-- The box that holds the arcs of the last move of a program (the least and the greatest corner of
all its boxes), if it has some. -/
def box (s : String) : Option (P3 × P3) := match parse cfg s with
  | .ok a => a.back?.bind fun m => match m.box with
    | [] => none
    | b :: bs => some (bs.foldl (fun (lo, hi) c =>
        (⟨min lo.x c.1.x, min lo.y c.1.y, min lo.z c.1.z⟩,
         ⟨max hi.x c.2.x, max hi.y c.2.y, max hi.z c.2.z⟩)) b)
  | .error _ => none

/-- The number of boxes of the last move. -/
def boxes (s : String) : Nat := match parse cfg s with
  | .ok a => (a.back?.map (·.box.length)).getD 0
  | .error _ => 0

/- An arc in the plane of Z and X (G18), clockwise as seen from +Y (`G2`): from the work origin to
10 mm to the right and 10 mm down, with its centre 10 mm to the right of the start: a quarter of a
circle of 10 mm, in boxes of 10 mm and a margin of a few micrometres. (`G3` takes the other way
round: three quarters, in boxes that follow it.) -/
#guard (box "G21 G54 G0 X0 Y0 Z0\nG18 G1 F100\nG2 X10 Z-10 I10 K0").map
    (fun b => (b.1.x, b.1.z, b.2.x, b.2.z)) == some (99998, -10001, 110001, 1)
#guard (box "G21 G54 G0 X0 Y0 Z0\nG18 G1 F100\nG3 X10 Z-10 I10 K0").map
    (fun b => (b.1.x, b.1.z, b.2.x, b.2.z)) == some (99999, -10002, 120002, 10002)
#guard boxes "G21 G54 G0 X0 Y0 Z0\nG18 G1 F100\nG3 X10 Z-10 I10 K0" == 4
/- The same in the plane of Y and Z (G19), with a helix along X. -/
#guard (box "G21 G54 G0 X0 Y0 Z0\nG19 G1 F100\nG2 X4 Y10 Z10 J10 K0").map
    (fun b => (b.1.x, b.1.y, b.1.z, b.2.x, b.2.y, b.2.z)) ==
  some (100000, 49998, -1, 104000, 60001, 10001)
/- A radius for the arc, the other words of the plane refused, what needs G17. -/
#guard (box "G21 G54 G0 X0 Y0 Z0\nG18 G1 F100\nG3 X10 Z-10 R10").isSome
#guard refused "G21 G54 G0 X0 Y0 Z0\nG18 G1 F100\nG3 X10 Z-10 J10" ==
  some "line 3: J in this plane of the arc (G17: I J, G18: I K, G19: J K)"
#guard refused "G21 G54 G0 X0 Y0 Z0\nG19 G1 F100\nG3 Y10 Z-10 I10" ==
  some "line 3: I in this plane of the arc (G17: I J, G18: I K, G19: J K)"
#guard refused "G21 G54 G18\nG81 X1 Z-5 R2 F100" ==
  some "line 2: G81: canned cycles are read in the plane G17 only"
#guard refused "G21 G54 G18\nG41 G1 X1 F100" ==
  some "line 2: G41 in a plane other than G17 is not read"

/- G64 P Q (a tolerance for the path) has no effect on the moves; L is read only with G10. -/
#guard (run "G21 G54 G64 P0.05 Q0.02\nG0 X1").toOption.map (·.length) == some 1
#guard refused "G21 G0 X1 L2" == some "line 1: L is read only with G10"
/- G10 L2: the offset G55 is set to (200, 20, 0) and used; with G91 it is added to. -/
#guard (parse { cfg with offsets := (55, ⟨0, 0, 0⟩) :: cfg.offsets }
    "G21 G90 G54\nG10 L2 P2 X200 Y20 Z0\nG55 G0 X1 Y1").toOption.map (·.map (·.b)) ==
  some #[⟨201000, 21000, 50000⟩]
#guard refused "G21\nG10 L2 P7 X1" == some "line 2: G10 L2: P is 1 to 6 (G54 to G59)"
#guard refused "G21\nG10 L1 P1 X1" == some "line 2: G10 is read as G10 L2 (the work offsets) only"
/- G90.1: the centre of an arc by the coordinates of the program (here a quarter circle round the
work origin, from (10, 0) to (0, 10)): the same moves as with I and J from the start. -/
#guard (parse cfg "G21 G54 G0 X10 Y0 Z0 \nG90.1 G3 X0 Y10 I0 J0 F100").toOption.map
    (·.back?.map (·.arc.map (·.c.x))) == some (some (some 100000))
#guard refused "G21 G54 G90.1\nG3 X0 Y10 I0 F100" ==
  some "line 2: G90.1: the centre needs both of its coordinates"

/- Parameters: a line `#n = expression`, and `#n` or `[expression]` in a word. -/
#guard (run "G21 G54 \n#1 = 10\n#2 = [#1 * 2 + 5]\nG0 X#1 Y[#2/4] Z-#1").toOption ==
  some [(4, true, ⟨0, 0, 50000⟩, ⟨110000, 56250, -10000⟩, 0, 0)]
/- A parameter changed by a subprogram that is called twice: the second call is 5 mm further. -/
#guard (run "G21 G54\n#1 = 0\nM98 P1 L2\nM30\nO1\nG0 X[#1]\n#1 = #1 + 5\nM99").toOption.map
    (·.map (·.2.2.2.1.x)) == some [100000, 105000]
#guard refused "G21 G54\nG0 X#1" == some "line 2: #1 is used before it is set"
#guard refused "G21 G54\n#1 = 1/3\nG0 X#1" ==
  some "line 3: an expression whose value is not a number of at most three decimals"
#guard refused "G21 G54\n#3000 = 1" ==
  some "line 2: #3000 is a variable of the controller, not set here"
#guard refused "G21 G54\n#1 = 4 / 0" == some "line 2: a division by zero in an expression"
#guard refused "G21 G54\n#1 = 4 G0 X1" ==
  some "line 2: a line that sets a parameter has nothing else on it"

/- Inches (`G20`): lengths are rounded to a micrometre, and the tool is made wider by 3 µm. -/
#guard (run "G20 G54\nG0 X1 Y0 Z0").toOption == some [(2, true, ⟨0, 0, 50000⟩,
  ⟨125400, 50000, 0⟩, 0, 0)]
#guard (run "G20 G54\nG0 X0.0001").toOption.map (·.map (·.2.2.2.1.x)) == some [100003]
#guard (parse cfg "G20 G54\nG0 X1").toOption.map (·.map (·.grow)) == some #[3]
#guard refused "G91 G20 G0 X1" == some "line 1: G20 with incremental coordinates (G91): the \
  rounding of each step would add up"
#guard refused "G20 G54 G91\nG0 X1" == some "line 1: G91 in inches: the rounding of each step \
  to a micrometre would add up, so incremental coordinates are read in millimetres only"
#guard refused "G20 G54 G0 X0.00001" ==
  some "line 1: X0.00001 is not a number of inches with at most 4 decimals"

/- Control: WHILE (three holes, 10 mm apart), IF .. GOTO, IF .. THEN, GOTO. -/
#guard (run "G21 G54\n#1 = 0\nWHILE [#1 LT 3] DO1\nG0 X[#1 * 10]\n#1 = #1 + 1\nEND1\nM30"
    ).toOption.map
    (·.map (·.2.2.2.1.x)) == some [100000, 110000, 120000]
#guard (run "G21 G54\n#1 = 2\nN10 G0 X#1\n#1 = #1 + 1\nIF [#1 LT 5] GOTO 10\nM30").toOption.map
    (·.map (·.2.2.2.1.x)) == some [102000, 103000, 104000]
#guard (run "G21 G54\nGOTO 20\nG0 X1\nN20 G0 X2\nM30").toOption.map
    (·.map (·.2.2.2.1.x)) == some [102000]
#guard (run "G21 G54\n#1 = 1\nIF [#1 EQ 1] THEN #2 = 7\nG0 X#2\nM30").toOption.map
    (·.map (·.2.2.2.1.x)) == some [107000]
#guard refused "G21 G54\nGOTO 99" ==
  some "line 2: GOTO 99: no line N99 in this program or subprogram"
#guard refused "G21 G54\n#1 = 0\nN1 #1 = #1 + 1\nGOTO 1" ==
  some "line 3: the program runs more lines than the reader allows (a subprogram that calls \
  itself, or a loop that is too long)"
#guard refused "G21 G54\nWHILE [1 GT 2] DO1\nG0 X1" == some "line 2: WHILE .. DO1 has no END1"
#guard refused "G21 G54\nEND1" == some "line 2: END1 without its WHILE .. DO1"
/- Functions and the parameters of the controller. -/
#guard (run "G21 G54\nG0 X[SQRT[16] + ABS[-2] + FIX[2.7] + FUP[2.1] + ROUND[2.5]]").toOption.map
    (·.map (·.2.2.2.1.x)) == some [114000]
#guard (run "G21 G54\nG0 X[SIN[30] * 10] Y[ACOS[0.5]] Z[7 MOD 3]").toOption.map
    (·.map (·.2.2.2.1)) == some [⟨105000, 110000, 1000⟩]
#guard refused "G21 G54\nG0 X[SQRT[2]]" ==
  some "line 2: SQRT[2/1] is not a number that is exact: the \
  functions SIN, COS, TAN, ASIN, ACOS, ATAN and SQRT are read where the result is a fraction"
/- The position at the end of the previous move, in the coordinates of the work (here 5 mm on). -/
#guard (run "G21 G54\nG0 X5 Y0 Z0\nG0 X[#5001 + 1]").toOption.map (·.map (·.2.2.2.1.x)) ==
  some [105000, 106000]
#guard (run "G21 G54\n#1 = #5221\nG0 X#1").toOption.map (·.map (·.2.2.2.1.x)) == some [200000]
#guard refused "G21 G54\nG0 X#3000" ==
  some "line 2: #3000 is a variable of the controller, not read"

/- G76 (fine boring) and G87 (back boring): the tool is shifted by Q in a direction that the
controller chooses, so the tip may be anywhere in the square of side 2 Q round the axis. -/
#guard (parse cfg "G21 G54 S1000 M3 T1 M6\nG98 G76 X50 Y20 Z-10 R2 Q1 F100").toOption.map
    (·.map (·.box.length)) == some #[0, 0, 0, 1]
#guard (parse cfg "G21 G54 S1000 M3 T1 M6\nG98 G87 X50 Y20 Z5 R-10 Q1 F100").toOption.map
    (·.map (·.box.length)) == some #[0, 1, 0, 1]
#guard refused "G21 G54 S1000 M3 T1 M6\nG76 X50 Y20 Z-10 R2 F100" ==
  some "line 2: G76 needs the shift of the tool (Q)"
#guard refused "G21 G54 S1000 M3 T1 M6\nG87 X50 Y20 Z-10 R2 Q1 F100" ==
  some "line 2: G87: the plane R (where the tool goes down) must be below Z"

/- AND, OR, XOR on whole numbers, in values and in conditions. -/
#guard (run "G21 G54\nG0 X[12 AND 10]\nG0 Y[12 OR 3]\nG0 Z[12 XOR 10]").toOption.map
  (·.map (·.2.2.2.1.y)) == some [0, 65000, 65000]
#guard (run "G21 G54\n#1 = 3\nIF [[#1 GT 0] AND [#1 LT 5]] THEN #2 = 7\nG0 X#2").toOption.map
  (·.map (·.2.2.2.1.x)) == some [107000]
#guard (run "G21 G54\n#1 = 9\n#2 = 1\nIF [[#1 GT 0] AND [#1 LT 5]] THEN #2 = 7\nG0 X#2"
    ).toOption.map
  (·.map (·.2.2.2.1.x)) == some [101000]
#guard (run "G21 G54\n#1 = 9\n#2 = 1\nIF [[#1 GT 0] OR [#1 LT 5]] THEN #2 = 7\nG0 X#2").toOption.map
  (·.map (·.2.2.2.1.x)) == some [107000]
#guard refused "G21 G54\nG0 X[1.5 AND 1]" ==
  some "line 2: AND is read on whole numbers that are not negative"

/- G65: a call of a macro, with arguments in local variables #1 to #33. -/
#guard (run "G21 G54\n#1 = 5\nG65 P9001 A2 B3\nG0 X#1\nM30\nO9001\nG0 Y[#1 * #2]\nM99"
    ).toOption.map
  (fun l => (l.map (·.2.2.2.1.x), l.map (·.2.2.2.1.y))) == some ([0, 105000], [56000, 56000])
#guard refused "G21 G54\nG65 P9001 A1\nM30" ==
  some "line 2: G65 P9001: no macro with this number after the end of the program"
#guard refused "G21 G54\nG65 P9001 O1\nM30\nO9001\nM99" ==
  some ("line 2: G65 with the word O1: the letters of the arguments are A B C D E F H I J K M Q " ++
    "R S T U V W X Y Z")
