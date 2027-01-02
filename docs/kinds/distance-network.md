# Distance network certificates

| `kind` | Claim |
|---|---|
| `"distance-network"` | the distances between points that stand near drawing positions and are joined by measured distances lie within stated limits, or no such positions exist |

A certificate of kind `distance-network` gives the `dimension` (2 or 3), the `points` with their
position on the drawing (`at`) and how far each coordinate may be from it (`within`, 0 for a
coordinate that fixes the reference), the measured `distances` with their limits, and either
`ranges` or a `conflict`:

```json
{ "kind": "distance-network", "dimension": 2,
  "points": [ { "name": "A", "at": [0, 0], "within": [0, 0] },
              { "name": "B", "at": [4000, 0], "within": [20, 0] } ],
  "distances": [ { "name": "AB", "from": "A", "to": "B", "low": 3998, "high": 4002 } ],
  "ranges": [ { "from": "A", "to": "B", "low": 3997, "high": 4003,
                "lowFrom": [[0, 1]], "highFrom": [[0, -1]] } ] }
```

The square of a distance is that of the drawing, plus twice a linear part in the displacements,
plus the square of the displacements, which the `within` values bound. So each measured distance
is a linear limit, with exact fractions and no square roots. `lowFrom`, `highFrom` and
`conflict` are multipliers of the distances as `[distance, y]`; any multipliers give a true
bound, so a program may find them approximately. Optional `rounds` narrow `within` first, one
`{point, axis, low, high}` for each coordinate.

Verdicts: `distances-bounded`, or `limits-in-conflict` when no positions fit.

Schema: [`schemas/distance-network.schema.json`](../../schemas/distance-network.schema.json);
definitions: `Englib/Geomatic/DistanceNetwork.lean`,
`Englib/Cert/Geomatic/DistanceNetwork.lean`. Python:
`distance_network_certificate(points=..., distances=..., ranges=...)`.

**What it proves**: every placement of the points within the stated bounds that meets all the
measured distances meets the ranges; with a conflict, there is none
(`VerifiedDistanceNetwork.sound`). The distance asked for need not have been measured.

**What it does not prove**: anything about positions further from the drawing than `within`
allows, such as a mirrored shape; that such a placement exists, when ranges are given; or which
distance is wrong, in a conflict. The ranges are not the smallest possible: they widen by about
the square of `within` over twice the distance. Angles are not measures here.
