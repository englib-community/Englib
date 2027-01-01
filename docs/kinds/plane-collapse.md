# Plane-collapse certificates

| `kind` | Claim |
|---|---|
| `"plane-collapse"` | a plane body of a rigid, perfectly plastic material carries its loads at a factor `lo`, and no stress field carries them above `hi` |

The collapse load of a body in plane strain, by finite element limit analysis: the ground under a
strip footing, a cut slope, a notched plate. The material is rigid and perfectly plastic with shear
strength `c` (Tresca; von Mises with `c = yield stress / √3`) and the associated flow rule. Loads
marked `live` are multiplied by the load factor; loads marked `dead`, such as the weight, are always
there.

**The mesh and the loads.** `nodes`, `triangles` (counterclockwise), `strength` or `strengthCells`.
Sides are named `[triangle, side]`, side `i` going from corner `i` to the next. `fixed` sides do not
move through the support and slip along it at a cost; `rollers` slide freely; `loads` give the total
force on a side (per unit of thickness); every other side on the edge is free. `body` and `weight`
are forces per area. Schema:
[`schemas/plane-collapse.schema.json`](../../schemas/plane-collapse.schema.json); definitions:
`Englib/Core/FiniteElement/TriCollapse.lean`, `Englib/Cert/Core/FiniteElement/PlaneCollapse.lean`.

**The lower bound** (`lower`): a stress at each corner of each triangle, linear in between. The
checker verifies, with fractions, balance in every triangle, equal forces on both sides of every
shared side, the loads, and `(σxx − σyy)² + 4 σxy² ≤ 4 c²` at every corner, which then holds
everywhere.

**The upper bound** (`upper`): a velocity at each corner of each triangle, which may jump along the
sides. The checker verifies that no volume changes and nothing moves into a neighbor or a support,
and that the plastic work is at most `hi` times the work of the live loads (less that of the dead
ones). The only square root is rounded up and checked.

A certificate may have one of the two or both. The checker also verifies that no two triangles
overlap and that no corner lies inside a side on the edge.

**Producing it.** `englib_cert.plane_collapse` (needs numpy and scipy) solves two linear programs.
[`footing_collapse.py`](../../examples/python/footing_collapse.py): a strip footing on clay, where
plasticity theory gives `(2 + π) c` exactly, between the two proved values. Finer meshes narrow the
range.

**What it does not cover.** Soils with friction, strain hardening, large displacements, buckling and
fracture. The upper bound is about stress fields that are continuous up to the sides of each
triangle (they may jump across sides). It says nothing about the safety of a real structure.
