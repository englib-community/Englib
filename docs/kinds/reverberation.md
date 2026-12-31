# Reverberation certificates

| `kind` | Claim |
|---|---|
| `"reverberation"` | a room's echo dies away fast enough (Sabine) |

A `reverberation` certificate gives `volume` (m³), one `coefficient` (0 to 1) and one `area` (m²) per surface, and `maxTime` (s). Schema:
[`schemas/reverberation.schema.json`](../../schemas/reverberation.schema.json).

**What it proves**: the reverberation time by Sabine's formula is at most `maxTime`, also when any surface absorbs more. When it fails, the checker gives the absorption needed.

<!-- validity -->
**Range of validity** (`reverberation`). The numbers `coefficient` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
