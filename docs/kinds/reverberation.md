# Reverberation certificates

| `kind` | Claim |
|---|---|
| `"reverberation"` | a room's echo dies away fast enough (Sabine) |

A `reverberation` certificate gives `volume` (m³), one `coefficient` (0 to 1) and one `area` (m²) per surface, and `maxTime` (s). Schema:
[`schemas/reverberation.schema.json`](../../schemas/reverberation.schema.json).

**What it proves**: the reverberation time by Sabine's formula is at most `maxTime`, also when any surface absorbs more. When it fails, the checker gives the absorption needed.
