# AC grid certificates

| `kind` | Claim |
|---|---|
| `"ac-grid"` | a grid in alternating current gives the powers asked, within its limits |

A certificate of kind `ac-grid` gives
`buses`, `lines`, `tolerance`, `low`, `high`.
A bus has `re`, `im`, `active`, `reactive`, `free`; a line `u`, `v`, `r`, `x`, `limit`.
Schema: [`schemas/ac-grid.schema.json`](../../schemas/ac-grid.schema.json); definitions:
`Englib/Electrical/Power/ACGrid.lean`, `Englib/Cert/Electrical/Power/ACGrid.lean`.

**What it proves**: a grid in alternating current gives the powers asked, within its limits.
