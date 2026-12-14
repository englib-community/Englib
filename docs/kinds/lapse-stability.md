# Atmospheric stability certificates

| `kind` | Claim |
|---|---|
| `"lapse-stability"` | a layer of dry air is stable: a lifted parcel is never warmer than the air around it |

A `lapse-stability` certificate claims that a layer of dry air is stable: a lifted parcel is never
warmer than the air around it (`Englib.FluidThermal.Fluid.LapseRate`), exactly when the measured
lapse rate is at most the dry adiabatic one `g / cp`. Units: K/m, m/s², J/(kg·K).

**What it does not prove**: dry air and a uniform lapse rate; condensing moisture lowers the
parcel's lapse rate.

Schema: [`schemas/lapse-stability.schema.json`](../../schemas/lapse-stability.schema.json);
authoritative definitions: `Englib/FluidThermal/Fluid/LapseRate.lean`,
`Englib/Cert/FluidThermal/LapseStability.lean`.
