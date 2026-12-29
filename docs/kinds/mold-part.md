# Moulded part certificates

| `kind` | Claim |
|---|---|
| `"mold-part"` | the surface of a part, as a triangle mesh, is closed and oriented, and every face is on the right side of the plane of parting, faces the way of its half of a two-part mould and is drafted by at least the stated angle |

A part for injection moulding or casting has to come out of its mould: no face may hold it back (an
**undercut**), and the faces along the pull direction need a **draft**, a small angle that lets the
part slide out. This certificate checks both on the surface mesh of the part, with whole numbers
only.

Schema: [`schemas/mold-part.schema.json`](../../schemas/mold-part.schema.json); definitions:
`Englib/Manufacturing/Mold/Defs.lean`, `Englib/Manufacturing/Mold.lean`,
`Englib/Cert/Manufacturing/MoldPart.lean`. Python: `mold_part_certificate`, `draft_sine`, `read_stl`, `suggest_pull`. Example:
`examples/python/mold_part.py`.

```json
{ "kind": "mold-part", "unit": "mm",
  "mesh": { "vertices": [[-10, -10, 0], [10, -10, 0], ...], "triangles": [[0, 2, 1], ...] },
  "pull": [0, 0, 1], "partingPoint": [0, 0, 5], "minDraftSine": 0.034899 }
```

Lengths in millimetres, at most three decimals. `pull` is a vector of whole numbers: the upper half
of the mould is lifted along it, the lower half the other way. `partingPoint` is any point of the
plane of parting (the plane through it, perpendicular to `pull`). The triangles list their three
vertices **counter-clockwise as seen from outside** the part. `minDraftSine` is the least sine of
the angle between a face and the pull direction: a wall along the pull direction has sine 0, a face
across it has sine 1. `draft_sine(degrees)` of the Python package gives the sine of an angle
**rounded up** (rounding down would accept a face a little too steep).

## What is checked

1. **A closed oriented surface.** Every corner is a vertex, the three vertices of a triangle are
   different, every directed edge of a triangle is used once, and its reverse is used once (by the
   neighbour). The edges are sorted (near-linear time), never compared two by two. The signed
   volume (the divergence theorem, with whole numbers) is positive: the order is counter-clockwise
   seen from outside.
2. **Each face has its half.** Every triangle has all its corners on or above the plane of parting
   (the upper half), or all on or below it (the lower half). A triangle that crosses the plane is
   refused.
3. **Each face faces the way it is pulled.** In the upper half the outward normal `n` has `n·d ≥ 0`
   (`d` the pull direction); in the lower half `n·d ≤ 0`.
4. **The draft.** `sn² |n|² |d|² ≤ sd² (n·d)²`, where `sn / sd` is the least sine: the angle between
   the plane of the face and the pull direction is at least the stated one.

## What it means

If the surface does not cross itself, a line along the pull direction enters and leaves the solid
alternately. Above the plane of parting it can only leave (every face looks up), so it meets the
surface at most once there; the same below. So each half of the mould lifts away without touching
the part: **no undercut**, with a draft.

## What is not checked

* That the surface does not cross itself, and that each vertex has a single ring of triangles:
  this is an assumption of the certificate.
* The form of the parting: it is a plane. A part whose parting surface is stepped (shut-offs,
  side actions, lifters) is refused where a face is across the plane, or is an undercut.
* Wall thickness, ribs and bosses, the gate and the vents, the cooling, the shrinkage, the
  surface finish, and the access of the tools that make the mould (those are other checks).

An example of each way to fail is in `examples/certificates/invalid_mold_part_*.json`: no draft, an
undercut (a waist), a hole in the mesh, the triangles in the other order, a plane of parting that
crosses a face. Each is refused with the triangle concerned.

## From an STL file

`read_stl(path_or_bytes)` reads a binary or a text (ASCII) STL file and returns `(vertices, triangles)` for
`mold_part_certificate`. The file is taken in mm and rounded to a micrometre (`decimals=3`); points that are
equal after the rounding become one vertex, so the triangles that STL keeps apart are joined. The certificate
is about the rounded mesh, within half a micrometre of the file. The normals of the file are ignored: the
order of the corners decides which side is outside (counter-clockwise from outside, the usual rule).
When several triangles are not in order, the answer names the first and says how many more there are.

## Which way does the mould open?

`suggest_pull(vertices, triangles, min_draft_degrees=2)` looks for a pull direction and a point of the plane of
parting that the checker will accept: it tries the three axes and the normals of the 20 largest faces, and
returns `{"pull": ..., "parting_point": ...}` (the arguments of `mold_part_certificate`) or `None`. It
only proposes: the certificate is checked as always. `None` means that none of these directions works, not
that the part cannot be moulded (a part with a side action, or a direction that is not in the list).
