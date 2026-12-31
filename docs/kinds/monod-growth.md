# Monod growth certificates

| `kind` | Claim |
|---|---|
| `"monod-growth"` | microbes grow at least at a specific rate at a substrate concentration, and at every higher one |

A `monod-growth` certificate claims that microbes grow at least at a given specific rate at a
substrate concentration, and at every higher one (`Englib.IndustrialBiotech.Monod`): the rate is
`μ_max S / (K_s + S)`, never above `μ_max`. Units: 1/h for the rates; one concentration unit for
`K_s` and `S`.

**What it does not prove**: Monod kinetics with one limiting substrate and no inhibition, with
constants measured at the temperature and pH of use.

Schema: [`schemas/monod-growth.schema.json`](../../schemas/monod-growth.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/Monod.lean`,
`Englib/Cert/IndustrialBiotech/MonodGrowth.lean`.

<!-- validity -->
**Range of validity** (`monod-growth`). The numbers `muMax`, `halfSaturation`, `substrate` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
