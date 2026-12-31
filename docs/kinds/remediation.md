# Remediation certificates

| `kind` | Claim |
|---|---|
| `"remediation"` | a decaying pollutant falls below a target by a given time |

A `remediation` certificate gives `start` and `target` levels (same unit), `rate` (1/day) and `time` (days). Schema:
[`schemas/remediation.schema.json`](../../schemas/remediation.schema.json).

**What it proves**: at that time, and at any later time, `start e^(-rate time) ≤ target`. The logarithm is bounded exactly, so no floating point is used.

<!-- validity -->
**Range of validity** (`remediation`). The numbers `rate`, `time` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
