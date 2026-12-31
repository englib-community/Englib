# Fibre certificates

| `kind` | Claim |
|---|---|
| `"fibre"` | an optical fibre link delivers enough light, with a margin |

A `fibre` certificate gives `power` (dBm), `attenuation` (dB/km), `length` (km), `losses` (dB, splices and connectors), `sensitivity` (dBm) and `margin` (dB). Schema:
[`schemas/fibre.schema.json`](../../schemas/fibre.schema.json).

**What it proves**: the received power is at least the sensitivity plus the margin, also for any shorter link. When it fails, the checker gives the longest link that works.

**Inputs refused**: a negative `length`, `losses` or `margin`.

<!-- validity -->
**Range of validity** (`fibre`). The numbers `attenuation`, `length` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
