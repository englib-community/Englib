# Treatment lagoon certificates

| `kind` | Claim |
|---|---|
| `"lagoon-outflow"` | a well-mixed lagoon brings a pollutant down to a target, for a detention time and any longer one |

In one well-mixed tank with first-order decay at the rate `k`, the outflow concentration is
`C₀ / (1 + k τ)` for the inflow `C₀` and the detention time `τ`
(`Englib.EnvironmentalBiotech.Lagoon.out`); the target is met exactly from `τ = (C₀ / Ct − 1) / k` on
(`Lagoon.meets_iff`). The check is exact; the theorem covers every longer detention, and a refusal
gives the detention needed.

**What it does not prove**: one well-mixed tank: real lagoons short-circuit, and several tanks in series do better; the
decay rate depends on the waste and falls in cold weather. The target comes from the discharge
permit or the regulation that applies.

Schema: [`schemas/lagoon-outflow.schema.json`](../../schemas/lagoon-outflow.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/Lagoon.lean`,
`Englib/Cert/EnvironmentalBiotech/Lagoon.lean`.

<!-- validity -->
**Range of validity** (`lagoon-outflow`). The numbers `rate`, `detention` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
