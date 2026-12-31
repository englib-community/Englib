# Ship brake power certificates

| `kind` | Claim |
|---|---|
| `"brake-power"` | the installed engine power covers the power needed to push a ship at a speed |

A `brake-power` certificate claims that the installed engine power covers the power needed to push a
ship at a speed: the effective power `R v`, divided by the hull, open-water, relative rotative and
shaft efficiencies (`Englib.Maritime.Propulsion`). Units: kN, m/s, kW; the efficiencies are
fractions.

**What it does not prove**: calm-water resistance and efficiencies from model tests or a cited
method; the sea margin for waves, wind and fouling comes on top and is another check.

Schema: [`schemas/brake-power.schema.json`](../../schemas/brake-power.schema.json);
authoritative definitions: `Englib/Maritime/Propulsion.lean`,
`Englib/Cert/Maritime/BrakePower.lean`.

<!-- validity -->
**Range of validity** (`brake-power`). The numbers `hull`, `openWater`, `rotative`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
