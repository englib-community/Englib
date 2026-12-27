# Fault-spread certificates

| `kind` | Claim |
|---|---|
| `"fault-spread"` | no fault can reach a hazard, given what affects what and the barriers |

A fault in one part can cause a fault in another. A `fault-spread` certificate lists the
`parts` and the `arrows` between them: `["cable", "battery"]` means a fault in the cable can
cause one in the battery. A part may be marked:

- `start`: a fault can start here;
- `barrier`: a fault reaching it goes no further (a fuse, a fire wall, a watchdog);
- `hazard`: a fault must never reach it.

**What it proves**: no fault that starts at a `start` part can reach a `hazard`, following the
arrows and stopping at barriers.

**What it does not prove**: that every way a fault can spread is drawn, or that each barrier
works. These stay under "evidence still needed".

**Report.** On a fail, the path the fault takes: `a fault can reach the hazard "battery":
controller software → display → cable → battery. Fix: put a barrier on this path (a fuse, a
wall, a watchdog), or remove one of its arrows`.

The checker finds every part a fault can reach, then checks in one pass that this set is closed
along the arrows and holds no hazard. The proof rests on that check, so large networks are fine.

Schema: [`schemas/fault-spread.schema.json`](../../schemas/fault-spread.schema.json); definitions:
`Englib/Practice/FaultSpread.lean`, `Englib/Cert/Practice/FaultSpread.lean`.

**Inputs refused**: no part where a fault starts, or no hazard, so nothing to prove.
