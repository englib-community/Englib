# Availability certificates

| `kind` | Claim |
|---|---|
| `"availability"` | a system works at least a target share of the time |

A part works for a while, fails, and is repaired. On average it works `MTBF` (mean time between
failures) and is down `MTTR` (mean time to repair). So it works `MTBF / (MTBF + MTTR)` of the
time. A system is a chain of parts that must all work. A part may have spare copies running
beside it: then it works while one copy works.

An `availability` certificate gives `timeUnit`, `target` (such as `999/1000`) and `parts`
(`name`, `mtbf`, `mttr`, optional `copies`, default 1).

**What it proves** (`VerifiedAvailability.enough`): the system works at least the target share
of the time. The model: long-run averages, independent failures, and switching to a copy always
works. Also proved: one more copy never makes a part less available (`Availability.group_mono`).

**Report.**
- A fail names the weakest part and two fixes: more copies, or a shorter repair time.
  Example: `not available enough: the system works 98.79% of the time, less than the 99.9%
  asked for; it is down 1.21% of the time, about 106 hours a year. The weakest part is pump
  (works 98.81% of the time). Fix: raise the copies of pump to 2 (now 1); or cut the repair
  time of pump to 1.68 hours (now 24)`.
- A pass gives the downtime and names copies you could drop.

With times in hours, the downtime is also given in hours a year (365.25 days).

Schema: [`schemas/availability.schema.json`](../../schemas/availability.schema.json); definitions:
`Englib/Practice/Availability.lean`, `Englib/Cert/Practice/Availability.lean`.
