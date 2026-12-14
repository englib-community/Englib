# Horizon distance certificates

| `kind` | Claim |
|---|---|
| `"horizon-range"` | a point at a distance is within the geometric horizon from a height, and so from any higher eye |

A `horizon-range` certificate claims that from a height a point at a distance is within the
geometric horizon, and so from any higher eye (`Englib.Geomatic.Horizon`): `d² ≤ 2 R h + h²`. Units:
m.

**What it does not prove**: the geometric horizon on a sphere; refraction, terrain and the target's
height are not counted.

Schema: [`schemas/horizon-range.schema.json`](../../schemas/horizon-range.schema.json);
authoritative definitions: `Englib/Geomatic/Horizon.lean`,
`Englib/Cert/Geomatic/HorizonRange.lean`.
