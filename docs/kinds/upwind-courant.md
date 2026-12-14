# Upwind scheme step certificates

| `kind` | Claim |
|---|---|
| `"upwind-courant"` | a first-order upwind step of the advection equation makes no new highs or lows |

An `upwind-courant` certificate claims that a first-order upwind step of the advection equation
makes no new highs or lows (`Englib.FluidThermal.Numerics.Upwind`): with the Courant number `ν = c
Δt / Δx` between 0 and 1, each new value lies between its two old neighbours. Units: m/s, s, m (or
any consistent set).

**What it does not prove**: one-dimensional linear advection with a constant speed on a uniform
grid; accuracy is another check.

Schema: [`schemas/upwind-courant.schema.json`](../../schemas/upwind-courant.schema.json);
authoritative definitions: `Englib/FluidThermal/Numerics/Upwind.lean`,
`Englib/Cert/FluidThermal/UpwindCourant.lean`.
