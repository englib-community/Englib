# Fuel range certificates

| `kind` | Claim |
|---|---|
| `"fuel-range"` | a ship goes at least a distance on its fuel, and so with any lower consumption |

A `fuel-range` certificate claims that a ship goes at least a distance on its fuel, and so with any
lower consumption (`Englib.Maritime.Endurance`): `v F / c`. Units: kn, t, t/h, nmi.

**What it does not prove**: constant speed and consumption; weather, fouling and the reserve shorten
the real range.

Schema: [`schemas/fuel-range.schema.json`](../../schemas/fuel-range.schema.json);
authoritative definitions: `Englib/Maritime/Endurance.lean`,
`Englib/Cert/Maritime/FuelRange.lean`.

<!-- validity -->
**Range of validity** (`fuel-range`). The numbers `consumption`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
