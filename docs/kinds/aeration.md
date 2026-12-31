# Aeration certificates

| `kind` | Claim |
|---|---|
| `"aeration"` | a tank supplies enough oxygen to its microbes |

An `aeration` certificate gives `kla` (1/h), `saturation` (mg/L), `uptake` (mg/(L h)) and `minimum` (mg/L). Schema:
[`schemas/aeration.schema.json`](../../schemas/aeration.schema.json).

**What it proves**: the steady oxygen level is at least the minimum, also for any lower demand. When it fails, the checker gives the `kLa` needed.

**Inputs refused**: a negative `uptake`.

<!-- validity -->
**Range of validity** (`aeration`). The numbers `kla`, `saturation`, `uptake` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
