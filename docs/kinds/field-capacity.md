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
