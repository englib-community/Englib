# Parcel area certificates

| `kind` | Claim |
|---|---|
| `"parcel-area"` | the area of a land parcel is exactly the one claimed |

A `parcel-area` certificate gives the corners `x`, `y` (m, in order around the parcel) and the `area` claimed (m²). Schema:
[`schemas/parcel-area.schema.json`](../../schemas/parcel-area.schema.json).

**What it proves**: the area is exactly half the shoelace sum, wherever the origin of the grid is.
