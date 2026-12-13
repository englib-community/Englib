# FMEA certificates

| `kind` | Claim |
|---|---|
| `"fmea"` | a table of failure modes is complete and every serious mode has an action |

An FMEA lists how each part can fail. Each failure mode gets three ratings, from 1 to `scale`:
`severity` (how bad), `occurrence` (how likely) and `detection` (how hard to see in time;
high is hard). Their product is the *risk number*.

An `fmea` certificate gives `scale`, `severityLevel` and `rpnLevel` (from the method or
standard followed, named in `method`), the `parts`, and the `modes`. Each mode has `part`,
`mode`, `effect`, the three ratings, and optionally `action` and `after` (the ratings expected
after the action).

**What it proves**:
- every part has at least one failure mode;
- every rating is on the scale;
- every mode with a severity or risk number at or above its level has an action;
- where `after` is given, the risk number after the action is below its level.

**What it does not prove**: that every way a part can fail is listed, that the ratings are
right, or that an action works. These stay under "evidence still needed".

**Report.** On a pass: the modes with the highest risk numbers. On a fail, every problem:
`the part "pipe" has no failure mode; "valve" sticks closed needs an action: severity 9
(level 9); "flow sensor" reads high: after the action the risk number is still 105 (level
100): the action is not enough`.

Schema: [`schemas/fmea.schema.json`](../../schemas/fmea.schema.json); definitions:
`Englib/Practice/FMEA.lean`, `Englib/Cert/Practice/FMEA.lean`.
