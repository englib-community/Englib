# Contour certificates

| `kind` | Claim |
|---|---|
| `"contour"` | the height of a point between two surveyed points is the interpolated one |

A `contour` certificate gives the heights `z1` and `z2` (m), the `fraction` of the way and the `height` claimed. Schema:
[`schemas/contour.schema.json`](../../schemas/contour.schema.json).

**What it proves**: the height is exactly `z1 + (z2 − z1) t` with `0 ≤ t ≤ 1`, so it lies between `z1` and `z2`.
