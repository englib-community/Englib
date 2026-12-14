# True airspeed certificates

| `kind` | Claim |
|---|---|
| `"true-airspeed"` | the true airspeed stays at most a limit, at this air density and in any denser air |

A `true-airspeed` certificate claims that, flying at an equivalent airspeed `EAS` in air of density
`ρ`, the true airspeed stays at most a limit, and so in any denser air (`Englib.Aerospace.AirData`):
the true airspeed is `EAS √(ρ₀ / ρ)`. The checker works with squares, so no square root is rounded.
Units: one speed unit for the equivalent airspeed and the limit; one density unit for `ρ₀` (sea
level) and `ρ`.

**What it does not prove**: the relation between equivalent and true airspeed for incompressible
flow; at high Mach numbers the compressible one applies. The densities and the limit (a flutter or
structural speed, for instance) are inputs.

Schema: [`schemas/true-airspeed.schema.json`](../../schemas/true-airspeed.schema.json);
authoritative definitions: `Englib/Aerospace/AirData.lean`,
`Englib/Cert/Aerospace/TrueAirspeed.lean`.
