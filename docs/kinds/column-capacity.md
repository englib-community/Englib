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

<!-- validity -->
**Range of validity** (`column-capacity`). The numbers `capacity` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
