# Manufacturing engineering (4014)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Are enough waiting places provided for the customers of a machine?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, queue_certificate

good = queue_certificate(arrive=8, serve=10, places=10, lost=F(3, 100))
bad = queue_certificate(arrive=8, serve=10, places=5, lost=F(3, 100))
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

8 customers an hour arrive, 10 are served. With 10 places at most 3 % are turned away; with 5 places more are. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Manufacturing.Additive` | 3D printing in layers | **the layers cover the part**, with less than one layer to spare |
| `Manufacturing.Bezier` | curves in CAD (Bézier) | **the curve stays inside its control points**; it starts and ends on them |
| `Manufacturing.Capability` | can this machine make this part? | **every value a part needs is within its machine's limits** |
| `Manufacturing.Casting` | when a casting freezes (Chvorinov) | **a riser with a larger modulus freezes after the casting** |
| `Manufacturing.Cnc` | the moves of a milling program against the travel of a machine and prisms of obstacles | **at every point of every move the tool is in the travel of the machine and touches no obstacle**; rapid moves are taken as the whole box of their ends |
| `Manufacturing.Cnc.Defs` | the lines of a 3-axis milling program (G0, G1, spindle, tools, offsets) read as moves | **what a program orders is defined by one function**; every code outside the subset is refused, with its line |
| `Manufacturing.DimensionChain` | dimensions on a drawing, tolerance stack-up | **every feature placed exactly once** (no missing, no redundant dimension); **the worst case meets each limit, and can happen** |
| `Manufacturing.FeatureControl` | GD&T frames on a drawing, checked against rule data | **every frame obeys the rule set given**: defined datums, none twice, a datum exactly when the symbol's rule asks; the rule set carries its sources and a review flag |
| `Manufacturing.Inventory` | how much to order at once | **the economic order quantity has the lowest cost** |
| `Manufacturing.Lithography` | resolution and depth of focus in lithography | **finer resolution costs depth of focus** |
| `Manufacturing.Machining` | cutting metal | **best speed** |
| `Manufacturing.Maintenance` | machines that break down | share of time working; best time between stops |
| `Manufacturing.Makespan` | lower bounds for the length of a production plan | **no plan on `m` machines finishes before the total work over `m`** |
| `Manufacturing.Mold` | the soundness of the check of a triangle mesh for a two-part mould | **a closed oriented mesh whose every triangle faces the way of its half of the mould and is drafted by at least the stated angle** |
| `Manufacturing.Mold.Defs` | a triangle mesh against a closed surface, a pull direction, a parting plane and a draft | **the mesh is a closed oriented surface; every triangle faces the way of its half of the mould and is drafted by at least the stated angle**, with whole numbers only |
| `Manufacturing.Mold.Surface` | the soundness of the grid, the separating axes, the wall segments and the rings of triangles of a triangle mesh | **a mesh that passes has no two crossing triangles, no pinched vertex, and no triangle met by the segment into the part from the centre of another** |
| `Manufacturing.Mold.Surface.Defs` | the checks of a triangle mesh for pinched vertices, crossing triangles and thin walls | **no vertex is pinched; no two triangles without a common vertex meet; from the centre of every triangle a segment of the stated length into the part meets no other triangle**, with whole numbers only |
| `Manufacturing.OEE` | overall equipment effectiveness (OEE) | **OEE is good output over the output possible in the planned time** |
| `Manufacturing.Packaging` | stacking boxes | **the bottom box holds the stack**; one more box would be too many |
| `Manufacturing.Precision` | measuring when it is warm | **a part and a scale of the same material read true at any temperature** |
| `Manufacturing.Print` | the moves of a printing program against the build volume and the limits of a printer | **at every point of every move the nozzle is in the build volume; every move is within the limits of speed and flow; the nozzle is hot when it extrudes; the temperatures are within the limits** |
| `Manufacturing.Print.Rest` | the lines of a printing program against the lines below them | **every line that extrudes rests on the bed or is within the stated overhang of a line below it, at every one of its points** |
| `Manufacturing.Quality` | quality control | **both risks of a sampling plan**; Chebyshev |
| `Manufacturing.Queue` | waiting lines | mean length; **share of customers lost** |
| `Manufacturing.Schedule` | project planning, orders | **a checked plan is the shortest** |
| `Manufacturing.Turning` | speeds and times on a lathe | the spindle speed found gives the cutting speed asked |
| `Manufacturing.Yarn` | yarn counts (tex, denier, metric count) | **denier is 9 times tex; tex times metric count is 1000** |
