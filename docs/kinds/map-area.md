# Map area certificates

| `kind` | Claim |
|---|---|
| `"map-area"` | a rectangle measured on a map at a scale covers a ground area within a range |

A `map-area` certificate claims that a rectangle measured `a × b` on a map at scale 1 : `S` covers a
ground area within a range (`Englib.Geomatic.Scale`): lengths grow by `S`, so areas grow by `S²`.
Units: one length unit on the map; its square, times the scale squared, on the ground.

**What it does not prove**: a flat map of a small area: a map projection changes the scale across a
large map, and paper maps shrink and stretch.

Schema: [`schemas/map-area.schema.json`](../../schemas/map-area.schema.json);
authoritative definitions: `Englib/Geomatic/Scale.lean`,
`Englib/Cert/Geomatic/MapArea.lean`.
