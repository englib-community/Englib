# Charging time certificates

| `kind` | Claim |
|---|---|
| `"charge-time"` | charging an energy at a power takes at most a time, and so with any more powerful charger |

A `charge-time` certificate claims that charging an energy at a power takes at most a time, and so
with any more powerful charger (`Englib.Automotive.ChargeTime`): `E / (P η)`. Units: kWh, kW, h.

**What it does not prove**: constant power: charging slows near full, so this fits the bulk of a
charge.

**Inputs refused**: `efficiency` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/charge-time.schema.json`](../../schemas/charge-time.schema.json);
authoritative definitions: `Englib/Automotive/ChargeTime.lean`,
`Englib/Cert/Automotive/ChargeTime.lean`.
