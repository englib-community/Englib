# Runoff certificates

| `kind` | Claim |
|---|---|
| `"runoff"` | the area-weighted runoff coefficient of a site is at most a limit |

A `runoff` certificate gives one `coefficient` and one `area` per surface, and the `limit`. Schema:
[`schemas/runoff.schema.json`](../../schemas/runoff.schema.json).

**What it proves**: the composite coefficient `∑ Cⱼ Aⱼ / ∑ Aⱼ` is at most the limit.

**Inputs refused**: a negative `coefficient`.

<!-- validity -->
**Range of validity** (`runoff`). The numbers `coefficient` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
