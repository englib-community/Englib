# Stall certificates

| `kind` | Claim |
|---|---|
| `"stall"` | a speed is above the stall speed |

A `stall` certificate gives the `weight` (N), the air `density` (kg/m³), the wing `area` (m²), the largest `liftCoefficient` and the `speed` (m/s). Schema:
[`schemas/stall.schema.json`](../../schemas/stall.schema.json).

**What it proves**: the lift `½ ρ V² S C_L` is at least the weight, so `V² ≥ 2 W / (ρ S C_L)`.

**Inputs refused**: a negative `weight` or `speed`.
