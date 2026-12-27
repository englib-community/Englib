# Regenerative braking certificates

| `kind` | Claim |
|---|---|
| `"regen-energy"` | regenerative braking returns at least an energy, never more than the kinetic energy released |

A `regen-energy` certificate claims that regenerative braking returns at least an energy when a
vehicle slows down, never more than the kinetic energy released (`Englib.Automotive.Regen`): `η m
(v₁² − v₂²) / 2`. Units: kg, m/s, J.

**What it does not prove**: an efficiency covering motor, inverter and battery; drag and friction
brakes take their part first.

**Inputs refused**: a negative `mass`; `efficiency` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/regen-energy.schema.json`](../../schemas/regen-energy.schema.json);
authoritative definitions: `Englib/Automotive/Regen.lean`,
`Englib/Cert/Automotive/Regen.lean`.
