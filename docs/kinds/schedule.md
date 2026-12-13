# Schedule certificates

| `kind` | Claim |
|---|---|
| `"schedule"` | a plan is possible and no plan is shorter |

A `schedule` certificate gives
`duration`, `before` (pairs of tasks, numbered from 0), `start`, `finish` and a `critical` chain.
Schema: [`schemas/schedule.schema.json`](../../schemas/schedule.schema.json); definitions: `Englib/Manufacturing/Schedule.lean`,
`Englib/Cert/Manufacturing/Schedule.lean`.

**What it proves**: a plan is possible and no plan is shorter.
