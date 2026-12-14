# Crash pulse certificates

| `kind` | Claim |
|---|---|
| `"crash-pulse"` | stopping from a speed over a crush distance decelerates on average by at most a value, and so with any longer crush |

A `crash-pulse` certificate claims that stopping from a speed over a crush distance decelerates on
average by at most a value, and so with any longer crush (`Englib.Automotive.CrashPulse`): `v² / (2
s)`. Units: m/s, m, m/s².

**What it does not prove**: a mean over the crush: peaks are higher, and the occupant's own
deceleration depends on the restraints.

Schema: [`schemas/crash-pulse.schema.json`](../../schemas/crash-pulse.schema.json);
authoritative definitions: `Englib/Automotive/CrashPulse.lean`,
`Englib/Cert/Automotive/CrashPulse.lean`.
