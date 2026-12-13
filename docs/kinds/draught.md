# Draught certificates

| `kind` | Claim |
|---|---|
| `"draught"` | a ship stays within its largest draught in less dense water |

A `draught` certificate gives `draught` (m) measured in water of `density` (kg/m³), the `lowestDensity` on the route and `maxDraught` (m). Schema:
[`schemas/draught.schema.json`](../../schemas/draught.schema.json).

**What it proves**: in any water at least as dense as `lowestDensity`, the draught is at most `maxDraught`. Wall-sided hull; not a load line survey.
