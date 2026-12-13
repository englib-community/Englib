# Weight and balance certificates

| `kind` | Claim |
|---|---|
| `"weight-balance"` | a loaded aircraft is within its mass and centre of gravity limits |

A `weight-balance` certificate gives one `mass` (kg) and one `arm` (m from the datum) per item, the `forward` and `aft` limits (m) and `maxMass` (kg). Schema:
[`schemas/weight-balance.schema.json`](../../schemas/weight-balance.schema.json).

**What it proves**: the total mass is at most `maxMass` and the centre of gravity lies between the limits.
