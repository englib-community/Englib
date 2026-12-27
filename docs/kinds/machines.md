# Machine certificates

| `kind` | Claim |
|---|---|
| `"machines"` | each part is within what its machine can do |

Can this machine make this part? A press brake bends sheets up to some length and thickness. A
lathe turns parts up to some diameter and holds some tolerance grade. This check is done while
designing, before anything is ordered.

A `machines` certificate lists `machines`, each with its `limits`: a `property` (`length`,
`thickness`, `inside bend radius`), a `unit`, and a `min`, a `max` or both. It lists `parts`,
each with the `machine` that makes it and its `needs`: a `property` and a `value`, in the unit
of that machine's limit. A tolerance grade is a number where lower is finer (IT6 is finer than
IT9), so a machine's finest grade is its `min`.

**What it proves** (`VerifiedMachines.within`): every value each part needs is within its
machine's limits.

**What it does not prove**: that the limits are right. They come from the machine's maker or
from the shop. Englib has no built-in machines.

**Report.** A refusal names the part, the machine and the value out of range. It suggests other
listed machines that can make the part: `"bracket" cannot be made on "press brake PB-100":
length 3500 mm is above its largest, 3000 mm. Fix: make it on "press brake PB-200", which can,
or change the design`. If the machine has no limit for a property the part needs, it says so.

**Inputs refused**: a limit with neither `min` nor `max`; two limits of one machine for the same
property; parts with no needs at all.

Schema: [`schemas/machines.schema.json`](../../schemas/machines.schema.json); definitions:
`Englib/Manufacturing/Capability.lean`, `Englib/Cert/Manufacturing/Capability.lean`.
