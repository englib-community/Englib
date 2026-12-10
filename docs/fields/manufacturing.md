# Manufacturing engineering (4014)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Manufacturing.Schedule` | project planning, orders | **a checked plan is the shortest** |
| `Manufacturing.FeatureControl` | GD&T frames on a drawing, checked against rule data | **every frame obeys the rule set given**: defined datums, none twice, a datum exactly when the symbol's rule asks; the rule set carries its sources and a review flag |
| `Manufacturing.DimensionChain` | dimensions on a drawing, tolerance stack-up | **every feature placed exactly once** (no missing, no redundant dimension); **the worst case meets each limit, and can happen** |
| `Manufacturing.Queue` | waiting lines | mean length; **share of customers lost** |
| `Manufacturing.Quality` | quality control | **both risks of a sampling plan**; Chebyshev |
| `Manufacturing.Maintenance` | machines that break down | share of time working; best time between stops |
| `Manufacturing.Machining` | cutting metal | **best speed** |
| `Manufacturing.Inventory` | how much to order at once | **the economic order quantity has the lowest cost** |
| `Manufacturing.Additive` | 3D printing in layers | **the layers cover the part**, with less than one layer to spare |
| `Manufacturing.Precision` | measuring when it is warm | **a part and a scale of the same material read true at any temperature** |
| `Manufacturing.Packaging` | stacking boxes | **the bottom box holds the stack**; one more box would be too many |
| `Manufacturing.Turning` | speeds and times on a lathe | the spindle speed found gives the cutting speed asked |
| `Manufacturing.Casting` | when a casting freezes (Chvorinov) | **a riser with a larger modulus freezes after the casting** |
| `Manufacturing.Bezier` | curves in CAD (Bézier) | **the curve stays inside its control points**; it starts and ends on them |
| `Manufacturing.Makespan` | lower bounds for the length of a production plan | **no plan on `m` machines finishes before the total work over `m`** |
| `Manufacturing.Lithography` | resolution and depth of focus in lithography | **finer resolution costs depth of focus** |
| `Manufacturing.Yarn` | yarn counts (tex, denier, metric count) | **denier is 9 times tex; tex times metric count is 1000** |
| `Manufacturing.OEE` | overall equipment effectiveness (OEE) | **OEE is good output over the output possible in the planned time** |
