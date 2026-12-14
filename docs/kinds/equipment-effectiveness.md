# Overall equipment effectiveness certificates

| `kind` | Claim |
|---|---|
| `"equipment-effectiveness"` | a machine's overall equipment effectiveness is at least a value |

An `equipment-effectiveness` certificate claims that a machine's overall equipment effectiveness
(OEE) is at least a given value (`Englib.Manufacturing.OEE`): it is the product of availability,
performance and quality, and never above any of the three. Units: fractions.

**What it does not prove**: the three factors measured over the same planned time, with the ideal
cycle time from the machine's rating.

Schema: [`schemas/equipment-effectiveness.schema.json`](../../schemas/equipment-effectiveness.schema.json);
authoritative definitions: `Englib/Manufacturing/OEE.lean`,
`Englib/Cert/Manufacturing/Effectiveness.lean`.
