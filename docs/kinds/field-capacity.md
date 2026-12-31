# Field capacity certificates

| `kind` | Claim |
|---|---|
| `"field-capacity"` | a farm machine covers at least an area per hour, and so at any higher speed |

A `field-capacity` certificate claims that a farm machine covers at least an area per hour, and so
at any higher speed (`Englib.OtherEngineering.FieldCapacity`): `w v e`. Units: m, m/h, m²/h.

**What it does not prove**: a field efficiency measured or taken from the method used for this
machine and field.

**Inputs refused**: `efficiency` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/field-capacity.schema.json`](../../schemas/field-capacity.schema.json);
authoritative definitions: `Englib/OtherEngineering/FieldCapacity.lean`,
`Englib/Cert/OtherEngineering/FieldCapacity.lean`.

<!-- validity -->
**Range of validity** (`field-capacity`). The numbers `efficiency`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
