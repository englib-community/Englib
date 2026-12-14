# Mercator scale factor certificates

| `kind` | Claim |
|---|---|
| `"mercator-scale"` | the Mercator scale factor at a latitude lies between 1 and a value |

A `mercator-scale` certificate claims that the Mercator projection's scale factor `1 / cos φ` at a
latitude lies between 1 and a value (`Englib.Geomatic.Mercator`), with the cosine bounded exactly.
Units: the latitude in radians; the scale has none.

**What it does not prove**: the spherical projection, with the latitude in radians and the cosine
bounded exactly.

Schema: [`schemas/mercator-scale.schema.json`](../../schemas/mercator-scale.schema.json);
authoritative definitions: `Englib/Core/Elementary/Trig.lean`,
`Englib/Cert/Geomatic/MercatorScale.lean`.
