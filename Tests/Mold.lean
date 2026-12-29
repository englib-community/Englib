/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: a moulded part as a triangle mesh

Topic: moulded part (draft, undercut).
-/

open Englib.Manufacturing.Mold

/-- A pyramid on a triangle in the plane z = 0, apex above: closed, oriented. Micrometres. -/
def pyramid : Mesh :=
  ⟨#[⟨-10000, -10000, 0⟩, ⟨10000, -10000, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 10000⟩],
   #[(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3)]⟩

/-- Pulled along z, the parting plane at the base, a least sine of 2/5 (the faces have 0.41 to
0.71). -/
def up : Mould := ⟨⟨0, 0, 1⟩, ⟨0, 0, 0⟩, 2, 5⟩

#guard pyramid.valid
#guard pyramid.closed
#guard 0 < pyramid.six
#guard checkMould up pyramid
#guard (diagnoseMould up pyramid).isNone
/- A least sine too large for the faces (their sines are 0.41 to 0.71). -/
#guard !checkMould { up with sn := 19, sd := 20 } pyramid
/- Pulled the other way, the part is the same (the halves change places); pulled along x, the
base is along the pull direction: no draft. -/
#guard checkMould { up with pull := ⟨0, 0, -1⟩ } pyramid
#guard !checkMould { up with pull := ⟨1, 0, 0⟩ } pyramid
#guard diagnoseMould { up with pull := ⟨1, 0, 0⟩ } pyramid ==
  some "triangle 0 (0, 2, 1) crosses the plane of parting; 1 more triangles are not in order"
/- A parting plane through the middle crosses the side faces. -/
#guard !checkMould { up with parting := ⟨0, 0, 5000⟩ } pyramid
#guard diagnoseMould { up with parting := ⟨0, 0, 5000⟩ } pyramid ==
  some "triangle 1 (0, 1, 3) crosses the plane of parting; 2 more triangles are not in order"
/- A hole (a triangle missing), the triangles in the other order, a vertex that does not exist. -/
#guard !({ pyramid with tris := pyramid.tris.pop }).closed
#guard !checkMould up { pyramid with tris := pyramid.tris.pop }
#guard !checkMould up { pyramid with tris := pyramid.tris.map fun (a, b, c) => (a, c, b) }
#guard !({ pyramid with tris := pyramid.tris.push (0, 1, 9) }).valid
/- Two triangles in the same sense on an edge (not a closed surface of two sheets). -/
#guard !({ pyramid with tris := pyramid.tris.push (0, 2, 1) }).closed
