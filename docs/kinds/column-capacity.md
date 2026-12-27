# Chromatography column capacity certificates

| `kind` | Claim |
|---|---|
| `"column-capacity"` | a chromatography column binds the product of one cycle, and so does any larger column |

A `column-capacity` certificate claims that a chromatography column binds a mass of product per
cycle, and so does any larger column (`Englib.IndustrialBiotech.ColumnCapacity`): `f q V`. Units:
g/L, L, g.

**What it does not prove**: the dynamic binding capacity at the residence time used; resin ageing
lowers it.

**Inputs refused**: `fraction` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/column-capacity.schema.json`](../../schemas/column-capacity.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/ColumnCapacity.lean`,
`Englib/Cert/IndustrialBiotech/ColumnCapacity.lean`.
