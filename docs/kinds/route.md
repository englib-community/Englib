# Route certificates

| `kind` | Claim |
|---|---|
| `"route"` | no route between two places is shorter |

A certificate of kind `route` gives
`links` (`a`, `b`, `length`; one way), `route` (places in order) and `prices` (one per place).
Places are numbered from 0. On the route, each length is the difference of two prices.
Schema: [`schemas/route.schema.json`](../../schemas/route.schema.json); definitions:
`Englib/Communications/Routing.lean`, `Englib/Cert/Communications/Routing.lean`.

**What it proves**: no route between two places is shorter.
