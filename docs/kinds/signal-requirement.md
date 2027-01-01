# Requirements with times on recorded signals

| `kind` | Claim |
|---|---|
| `"signal-requirement"` | a requirement with times (signal temporal logic) holds, or is violated, on a recorded run |

"Within 2 s of a stop request the speed is at most 0.1 m/s": a test log either keeps such a
requirement or not, and the checker says which, with exact fractions.

```json
{"kind": "signal-requirement",
 "times": [0, 1, 2, 3],
 "signals": [{"name": "stop", "values": [0, 1, 1, 1]},
             {"name": "speed", "values": [2, 2, "1/20", 0]}],
 "requirement": {"op": "always", "from": 0, "to": 1,
                 "of": {"op": "implies",
                        "if": {"op": "atLeast", "signal": "stop", "value": 1},
                        "then": {"op": "eventually", "from": 0, "to": 2,
                                 "of": {"op": "atMost", "signal": "speed", "value": "1/10"}}}}}
```

Operators: `atLeast`, `atMost` (`signal`, `value`), `not`, `and`, `or` (`of`), `implies` (`if`,
`then`), `always`, `eventually` (`from`, `to`, `of`), `once` and `historically` (the same, looking
back: `from` and `to` are times before), `until` (`from`, `to`, `hold`, `reach`: `reach` is met
in the window and `hold` is true until then) and `since` (the same, looking back: `reach` was met
in the window and `hold` has been true from then on). The requirement is read at the first sample time.

**Two readings.** Without `rate`, the claim is about the samples only: a short spike between two
of them is not seen, and the verdict says so. With a `rate` for every signal (the most it changes
per unit of time, from the physics or the sensor filter), the claim is about **every** signal
through the samples that respects it (`Cert.VerifiedRequirement.holds_between`,
`.fails_between`).

`margin` asks for more: the limits are kept, or missed, by at least that much.

**Verdicts.** `requirement-holds`, `requirement-violated`. If neither can be shown the
certificate is refused: the record ends before a window does, a value is closer to a limit than
the margin, or the samples are too far apart for the rate. A window is read strictly: `always`
holds only when the whole window is on record, and so does `historically`. Between samples the intervals that touch the end of a window count too, so a value
just after the window can leave it undecided.

Schema: [`schemas/signal-requirement.schema.json`](../../schemas/signal-requirement.schema.json).
Python: `signal_requirement_certificate(times, signals, requirement, rates=None, margin=0)`.
The checking time grows as the number of samples times the size of the requirement, up to a
logarithm.

**What it does not cover.** That the sensors read the true values and the clock is right; requirements on several signals at once other than by combining conditions on each.

The logic: O. Maler and D. Nickovic, *Monitoring temporal properties of continuous signals*,
FORMATS 2004; the margin: A. Donzé and O. Maler, *Robust satisfaction of temporal logic over
real-valued signals*, FORMATS 2010.
