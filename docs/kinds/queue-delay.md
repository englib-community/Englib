# Queue delay certificates

| `kind` | Claim |
|---|---|
| `"queue-delay"` | packets wait at most a mean time in a single-server queue, and so with less traffic; Little's law holds |

A `queue-delay` certificate claims that packets wait at most a mean time in a single-server queue,
and so with any less traffic (`Englib.Communications.Queue`, M/M/1): the mean time in the system is
`1 / (μ − λ)`, and Little's law gives the number in the system. Units: packets per second, seconds.

**What it does not prove**: Poisson arrivals, exponential service, one server and an infinite
buffer; single packets wait much longer than the mean.

Schema: [`schemas/queue-delay.schema.json`](../../schemas/queue-delay.schema.json);
authoritative definitions: `Englib/Communications/Queue.lean`,
`Englib/Cert/Communications/QueueDelay.lean`.
