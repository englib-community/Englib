# Slope distance reduction certificates

| `kind` | Claim |
|---|---|
| `"slope-reduction"` | a slope distance with a height difference reduces to a horizontal distance within a range |

A `slope-reduction` certificate claims that a slope distance `s` measured with a height difference
`h` reduces to a horizontal distance within a range (`Englib.Geomatic.SlopeDistance`): the
horizontal distance is `√(s² − h²)`. The checker works with squares, so no square root is rounded.
Units: one length unit.

**What it does not prove**: a straight line of sight over a short distance: refraction and the
curvature of the Earth matter over long lines, and the height difference must account for the
instrument and target heights.

Schema: [`schemas/slope-reduction.schema.json`](../../schemas/slope-reduction.schema.json);
authoritative definitions: `Englib/Geomatic/SlopeDistance.lean`,
`Englib/Cert/Geomatic/SlopeReduction.lean`.
