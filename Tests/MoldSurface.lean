/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: a moulded part, vertices that pinch, triangles that cross, thin walls

Topic: moulded part (draft, undercut).
-/

open Englib.Manufacturing.Mold

/-- A pyramid on a triangle in the plane z = 0, apex above (micrometres). -/
def pyr : Mesh :=
  ⟨#[⟨-10000, -10000, 0⟩, ⟨10000, -10000, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 10000⟩],
   #[(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3)]⟩

/-- A cube of 10 mm, two triangles to a face, counter-clockwise from outside. -/
def cube : Mesh :=
  ⟨#[⟨0, 0, 0⟩, ⟨10000, 0, 0⟩, ⟨10000, 10000, 0⟩, ⟨0, 10000, 0⟩,
     ⟨0, 0, 10000⟩, ⟨10000, 0, 10000⟩, ⟨10000, 10000, 10000⟩, ⟨0, 10000, 10000⟩],
   #[(0, 3, 2), (0, 2, 1), (4, 5, 6), (4, 6, 7), (0, 1, 5), (0, 5, 4), (1, 2, 6), (1, 6, 5),
     (2, 3, 7), (2, 7, 6), (3, 0, 4), (3, 4, 7)]⟩

/-- Two pyramids that touch in one vertex (the apex of the first is the corner 0 of the second,
moved by 10 mm on each axis): a closed oriented mesh in which that vertex has two rings. -/
def bowtie : Mesh :=
  ⟨#[⟨-10000, -10000, 0⟩, ⟨10000, -10000, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 10000⟩,
     ⟨0, 0, 0⟩, ⟨20000, 0, 10000⟩, ⟨10000, 20000, 10000⟩, ⟨10000, 10000, 20000⟩],
   #[(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3), (3, 6, 5), (3, 5, 7), (5, 6, 7), (6, 3, 7)]⟩

#guard pyr.closed && cube.closed && bowtie.closed
#guard pyr.fansOk
#guard cube.fansOk
#guard !bowtie.fansOk
#guard bowtie.pinched? == some 3
#guard pyr.pinched?.isNone

/- Triangles that do not cross: a pyramid, a cube; two pyramids that go through each other. -/
#guard pyr.noCross pyr.cellSize
#guard cube.noCross cube.cellSize
#guard cube.noCross 1000 && cube.noCross 1000000
#guard !cube.noCross 0
/-- A pyramid and the same, moved up by 5 mm: they go through each other. -/
def twin : Mesh :=
  ⟨pyr.verts ++ pyr.verts.map (fun p => ⟨p.x + 3000, p.y, p.z + 5000⟩),
   pyr.tris ++ pyr.tris.map (fun (a, b, c) => (a + 4, b + 4, c + 4))⟩
#guard !twin.noCross twin.cellSize
#guard twin.crossing? twin.cellSize |>.isSome
/- The same pyramids, far apart: they do not meet. -/
def apartTwin : Mesh :=
  ⟨pyr.verts ++ pyr.verts.map (fun p => ⟨p.x + 40000, p.y, p.z⟩),
   pyr.tris ++ pyr.tris.map (fun (a, b, c) => (a + 4, b + 4, c + 4))⟩
#guard apartTwin.noCross apartTwin.cellSize
#guard apartTwin.noCross 1

/- Wall: from the centre of each face of the cube, a segment into the part. The opposite face is
10 mm away: a limit of 9 mm passes, 11 mm does not. -/
#guard cube.wallOk 1000 cube.cellSize
#guard cube.wallOk 9000 cube.cellSize
#guard !cube.wallOk 11000 cube.cellSize
#guard (cube.thin? 11000 cube.cellSize).isSome
#guard (cube.thin? 9000 cube.cellSize).isNone
/- A slab 1 mm thick: thin for 2 mm. -/
def slab : Mesh :=
  ⟨cube.verts.map (fun p => ⟨p.x, p.y, p.z / 10⟩), cube.tris⟩
#guard slab.wallOk 500 slab.cellSize
#guard !slab.wallOk 2000 slab.cellSize
