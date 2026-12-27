# Logic-level certificates

| `kind` | Claim |
|---|---|
| `"logic-levels"` | each chip input reads the output driving it right, and is never overdriven |

A digital output sends a low (at most `vol` volts) or a high (at least `voh`, at most `top`). The
input it drives reads anything up to `vil` as low and anything from `vih` as high. A voltage above
its `vmax` can damage it. The room left (the *noise margin*) protects against noise.

A `logic-levels` certificate lists `links`: `name`, `driver` (`vol`, `voh`, `top`, from its
datasheet) and `receiver` (`vmax`, and either `family`, `TTL` or `CMOS` with its `supply`, or
`vil` and `vih` from its datasheet). Optional `margin`: the room wanted on both sides, in V.

**What it proves** (`VerifiedLogicLevels.reads`): every high the output sends is read as high,
every low as low, each with the margin, and no output damages its input.

**Usual thresholds.** TTL inputs: 0.8 V and 2 V. CMOS inputs: 30% and 70% of their supply. From
the Wikipedia page "Logic level". A real part's datasheet may differ: give `vil` and `vih` then.

**Report.**
- `sensor alert: a high may be only 2.9 V, but the input needs 3.7 V to read it as high (with
  the 0.2 V margin). Fix: use a level shifter, or an input with TTL levels (such as 74HCT),
  which reads 2 V as high`.
- `display data: the output can reach 5 V, more than the 3.6 V the input takes. Fix: use a level
  shifter, or an input that takes 5 V`.
- A pass names the link with the least room against noise.

Schema: [`schemas/logic-levels.schema.json`](../../schemas/logic-levels.schema.json); definitions:
`Englib/Electronics/LogicLevels.lean`, `Englib/Cert/Electronics/LogicLevels.lean`.

**Inputs refused**: a negative `margin`.
