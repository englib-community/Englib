# Conveyor certificates

| `kind` | Claim |
|---|---|
| `"conveyor"` | a belt conveyor carries at least the required mass flow |

A `conveyor` certificate gives the bulk `density` (kg/m³), the filled cross-section `area` (m²), the belt `speed` (m/s) and the `demand` (kg/s). Schema:
[`schemas/conveyor.schema.json`](../../schemas/conveyor.schema.json).

**What it proves**: `ρ A v` is at least the demand, so the speed is at least `Q / (ρ A)`.
