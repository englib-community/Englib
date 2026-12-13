# Cross-section certificates

| `kind` | Claim |
|---|---|
| `"polygon-section"` | the exact area, centroid and second moments (and section moduli) of a cross-section bounded by polygons, with holes; the rings are simple, apart, and the holes inside |

A `polygon-section` certificate gives `outer`, the corners `(y, z)` of the outer ring
(anticlockwise), `holes` (each a ring of corners, clockwise; may be empty or left out), and the
claimed `area`, `centroid` (`[c_y, c_z]`), `Iy = ∫ (z − c_z)²`, `Iz = ∫ (y − c_y)²` and
`Iyz = ∫ (y − c_y)(z − c_z)`; optionally `Wy = Iy / max |z − c_z|` and `Wz = Iz / max |y − c_y|`
(largest distances over the corners). Schema:
[`schemas/polygon-section.schema.json`](../../schemas/polygon-section.schema.json); definitions:
`Englib/Core/Structure/PolygonSection.lean`, `Englib/Cert/Core/Structure/PolygonSection.lean`.

The checker computes every value exactly, as sums over the edges of the moments of the triangle
each edge makes with the origin, and compares. It also checks, exactly, that each ring is simple
(no edge of zero length, no two edges crossing or touching except where they follow each
other, no edge turning straight back), that no two rings touch, that every corner of every hole
is inside the outer ring and outside the other holes, and that the rings turn the right way.

**What it proves** (`VerifiedPolygonSection.Iy_eq`, `Iz_eq`, `Iyz_eq`): the claimed values are
the moments of the section moved so that its centroid is at the origin; the sums do not depend
on the point the triangles are drawn from (`PolygonSection.fanMoments_indep`) and obey the
parallel axis laws (`fanMoments_translate`). Evidence: the corners are those of the real
section; that the sums are the integrals over the region is Green's theorem, and that a simple
ring bounds one region is the Jordan curve theorem (standard mathematics, not proved here).

**Messages** give the exact value: `Iy (∫ (z − c_z)²): the certificate says 17537408/3, but the
corners give exactly 5881472`; `outer: edges 1 (from (150, 0)) and 3 (from (150, 100)) cross or
touch`.
