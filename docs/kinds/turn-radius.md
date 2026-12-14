# Level turn radius certificates

| `kind` | Claim |
|---|---|
| `"turn-radius"` | an aircraft turning level at a speed with a load factor turns within a radius, and so with any higher load factor |

A `turn-radius` certificate claims that an aircraft turning level at a speed with a load factor
turns within a radius, and so with any higher load factor (`Englib.Aerospace.TurnRadius`): the
radius is `v² / (g √(n² − 1))`, with the square root bounded exactly. Units: m/s, m/s², m; the load
factor has none.

**What it does not prove**: a steady, level, coordinated turn; the load factor allowed by the
structure and the stall boundary are other checks.

Schema: [`schemas/turn-radius.schema.json`](../../schemas/turn-radius.schema.json);
authoritative definitions: `Englib/Core/Elementary/Sqrt.lean`,
`Englib/Cert/Aerospace/TurnRadius.lean`.
