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

<!-- validity -->
**Range of validity** (`regen-energy`). The numbers `efficiency`, `fromSpeed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
