# Static rollover threshold certificates

| `kind` | Claim |
|---|---|
| `"rollover-threshold"` | a rigid vehicle does not lift its inner wheels below a lateral acceleration |

A `rollover-threshold` certificate claims that a rigid vehicle does not lift its inner wheels below
a lateral acceleration (`Englib.Automotive.Rollover`): the threshold is `g t / (2 h)`, and up to it
the weight's moment holds the vehicle. Units: m/s², m.

**What it does not prove**: a rigid body on a flat road; suspension roll and tyre deflection lower
the real threshold, and tripped rollovers are not covered.

**Inputs refused**: a negative `gravity` or `track`.

Schema: [`schemas/rollover-threshold.schema.json`](../../schemas/rollover-threshold.schema.json);
authoritative definitions: `Englib/Automotive/Rollover.lean`,
`Englib/Cert/Automotive/Rollover.lean`.
