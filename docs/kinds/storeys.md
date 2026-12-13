# Storeys certificates

| `kind` | Claim |
|---|---|
| `"storeys"` | a building pushed sideways by given forces is strong and stiff enough (no standard is checked) |

A certificate of kind `storeys` gives
`force`, `stiffness`, `strength`, `drift` (lists, lowest floor first).
Schema: [`schemas/storeys.schema.json`](../../schemas/storeys.schema.json); definitions:
`Englib/Civil/Seismic/Storeys.lean`, `Englib/Cert/Civil/Seismic/Storeys.lean`.

**What it proves**: a building pushed sideways by given forces is strong and stiff enough (no standard is checked).
