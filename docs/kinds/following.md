# Following certificates

| `kind` | Claim |
|---|---|
| `"following"` | a car behind stops before the car in front does |

A `following` certificate gives `speed` (m/s), `reaction` (s), `leaderBraking` and `followerBraking` (m/s²) and `gap` (m). Schema:
[`schemas/following.schema.json`](../../schemas/following.schema.json).

**What it proves**: if the car in front brakes at once, the car behind still stops before the place where the car in front stops. The car behind must brake at least as hard.

**Inputs refused**: a negative `speed` or `reaction`.

<!-- validity -->
**Range of validity** (`following`). The numbers `leaderBraking`, `followerBraking`, `reaction`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
