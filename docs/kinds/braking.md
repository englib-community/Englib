# Braking certificates

| `kind` | Claim |
|---|---|
| `"braking"` | a car stops within a free distance |

A certificate of kind `braking` gives
`speed`, `reaction`, `slowing`, `distance`.
Schema: [`schemas/braking.schema.json`](../../schemas/braking.schema.json); definitions:
`Englib/Automotive/Braking.lean`, `Englib/Cert/Automotive/Braking.lean`.

**What it proves**: a car stops within a free distance.

<!-- validity -->
**Range of validity** (`braking`). The numbers `slowing`, `speed`, `reaction` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
