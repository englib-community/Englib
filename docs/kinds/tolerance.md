# Tolerance certificates

| `kind` | Claim |
|---|---|
| `"tolerance"` | a weighted sum of parts with tolerances stays within limits |

A `tolerance` certificate gives
`parts` (`weight`, `nominal`, `tolerance`), `low` and `high`.
Schema: [`schemas/tolerance.schema.json`](../../schemas/tolerance.schema.json); definitions: `Englib/Core/Uncertainty.lean`,
`Englib/Cert/Core/Uncertainty.lean`.

**What it proves**: a weighted sum of parts with tolerances stays within limits.
