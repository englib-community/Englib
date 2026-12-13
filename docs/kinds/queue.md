# Queue certificates

| `kind` | Claim |
|---|---|
| `"queue"` | a waiting line with few places loses few customers |

A certificate of kind `queue` gives
`arrive`, `serve`, `places`, `lost`.
Schema: [`schemas/queue.schema.json`](../../schemas/queue.schema.json); definitions:
`Englib/Manufacturing/Queue.lean`, `Englib/Cert/Manufacturing/Queue.lean`.

**What it proves**: a waiting line with few places loses few customers.
