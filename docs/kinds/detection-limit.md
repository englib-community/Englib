# Detection limit certificates

| `kind` | Claim |
|---|---|
| `"detection-limit"` | a sensor or an assay detects a concentration: its signal is at least the blank plus `k` standard deviations |

With a linear calibration of slope `m`, a blank of mean `b` and standard deviation `σ`, the signal
at the concentration `x` is `b + m x` (`Englib.EnvironmentalBiotech.Detection.signal`); it is at
least `b + k σ` exactly from the limit `k σ / m` on (`Detection.detected_iff`). The check is exact;
the theorem covers every higher concentration.

**What it does not prove**: a linear calibration near the limit; the blank statistics from enough repeats; the factor
`k` (often 3) comes from the method or guideline that applies, which the certificate carries.
Detection is not quantification (often `10 σ / m`).

**Inputs refused**: a negative `sigma` or `factor`.

Schema: [`schemas/detection-limit.schema.json`](../../schemas/detection-limit.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/Detection.lean`,
`Englib/Cert/EnvironmentalBiotech/Detection.lean`.

<!-- validity -->
**Range of validity** (`detection-limit`). The numbers `sigma`, `slope`, `concentration` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
