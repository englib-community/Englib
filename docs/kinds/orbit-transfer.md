# Orbit transfer certificates

| `kind` | Claim |
|---|---|
| `"orbit-transfer"` | the two-burn (Hohmann) transfer between two round orbits needs at most the push available |

Around one round planet of gravity parameter `μ` (m³/s²), a spacecraft on a round orbit of
radius `r1` (m, from the planet's centre) reaches the round orbit `r2 > r1` with two short
pushes in the direction of flight: one to enter the transfer ellipse, one to leave it at `r2`
(`Englib.Aerospace.Transfer.deltaV`). The speeds on the ellipse follow from keeping energy and
spin (`Transfer.IsEllipse.low_eq`, `high_eq`). The certificate claims that the sum of the two
pushes is at most `budget` (m/s); the checker bounds the four square roots exactly.

**What it does not prove**: one round planet (no flattening, no Moon or Sun), pushes short
enough to count as instant, no plane change, no gravity or steering losses, and the margin a
mission needs on top. For a transfer to a lower orbit, swap the radii: the pushes are the same.

Schema: [`schemas/orbit-transfer.schema.json`](../../schemas/orbit-transfer.schema.json);
authoritative definitions: `Englib/Aerospace/Transfer.lean`, `Englib/Cert/Aerospace/Transfer.lean`.
