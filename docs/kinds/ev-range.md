# Electric car range certificates

| `kind` | Claim |
|---|---|
| `"ev-range"` | an electric car goes at least a given distance on one charge, at a steady speed and every lower one |

At a steady speed `v` on a flat road, a car spends per metre its rolling resistance `c` and its
air drag `k v²` (`Englib.Automotive.Electric.use`); with the energy `E` delivered at the wheels it
goes `E / (c + k v²)`. The certificate claims at least `minRange`; the check is exact, and the
theorem covers every lower speed (`Electric.range_anti`). When it fails, the checker says how
much of the energy goes into air drag at that speed.

**What it does not prove**: steady speed on a flat road without wind; no heating or cooling, no
hills, no braking; the energy at the wheels, after the losses of the battery, inverter and
motor; coefficients from coast-down tests.

Schema: [`schemas/ev-range.schema.json`](../../schemas/ev-range.schema.json);
authoritative definitions: `Englib/Automotive/Electric.lean`, `Englib/Cert/Automotive/Electric.lean`.

<!-- validity -->
**Range of validity** (`ev-range`). The numbers `rolling`, `drag`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
