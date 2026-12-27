# Parcel area certificates

| `kind` | Claim |
|---|---|
| `"parcel-area"` | the area of a land parcel is exactly the one claimed |

A `parcel-area` certificate gives the corners `x`, `y` (m, in order around the parcel) and the `area` claimed (m²). Schema:
[`schemas/parcel-area.schema.json`](../../schemas/parcel-area.schema.json).

**What it proves**: the area is exactly half the shoelace sum, wherever the origin of the grid is.
That is the area of the parcel when its sides do not cross each other.

**Inputs refused**: corners out of order, so that two sides cross (in a figure of eight the formula
subtracts one loop from the other). The checker compares the sides of a parcel of up to 300
corners; above that, the verdict says that it did not. Sides that only touch are accepted: the first
corner given again at the end, or a cut to a hole and back.
