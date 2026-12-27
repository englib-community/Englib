# Biofilter loading certificates

| `kind` | Claim |
|---|---|
| `"biofilter-load"` | a biofilter gives at least a residence time and receives at most a mass loading |

A `biofilter-load` certificate claims that a biofilter gives at least a residence time and receives
at most a mass loading (`Englib.EnvironmentalBiotech.Biofilter`): `V / Q` and `Q C₀ / V`, the
loading being the concentration over the residence time. Units: m³, m³/s, g/m³, s, g/(m³·s).

**What it does not prove**: design values from the method used and tests on the compound; moisture,
temperature and age change the capacity.

**Inputs refused**: a negative `inlet`.

Schema: [`schemas/biofilter-load.schema.json`](../../schemas/biofilter-load.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/Biofilter.lean`,
`Englib/Cert/EnvironmentalBiotech/Biofilter.lean`.
