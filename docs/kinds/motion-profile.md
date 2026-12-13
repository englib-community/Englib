# Motion profile certificates

| `kind` | Claim |
|---|---|
| `"motion-profile"` | a trapezoidal move covers a distance within a time limit |

A `motion-profile` certificate gives the `distance` (m), the cruise `speed` (m/s), the `acceleration` (m/s²) and the `time` allowed (s). Schema:
[`schemas/motion-profile.schema.json`](../../schemas/motion-profile.schema.json).

**What it proves**: the move reaches the cruise speed (`v²/a ≤ d`) and ends by `d / v + v / a ≤ T`.
