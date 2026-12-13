# Braking certificates

| `kind` | Claim |
|---|---|
| `"braking"` | a car stops within a free distance |

A certificate of kind `braking` gives
`speed`, `reaction`, `slowing`, `distance`.
Schema: [`schemas/braking.schema.json`](../../schemas/braking.schema.json); definitions:
`Englib/Automotive/Braking.lean`, `Englib/Cert/Automotive/Braking.lean`.

**What it proves**: a car stops within a free distance.
