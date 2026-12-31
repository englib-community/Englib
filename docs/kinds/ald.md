# ALD certificates

| `kind` | Claim |
|---|---|
| `"ald"` | enough deposition cycles to reach a film thickness |

An `ald` certificate gives `target` (nm), `growth` (nm per cycle) and `cycles`. Schema:
[`schemas/ald.schema.json`](../../schemas/ald.schema.json).

**What it proves**: the film is at least the target, and the recipe uses at least the fewest cycles that work.

<!-- validity -->
**Range of validity** (`ald`). The numbers `growth` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
