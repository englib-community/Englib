# Operating-range certificates

| `kind` | Claim |
|---|---|
| `"operating-range"` | every part is rated for the conditions of the place where it is used |

Each part is made for a range of conditions: temperature, humidity, altitude, vibration. The
place where it is used has its own range. The part fits when its range covers the place's.

An `operating-range` certificate gives `zones` (places, each with `conditions`: `condition`,
`unit`, `lo`, `hi`) and `parts` (each with `name`, `zone` and `ratings`: `condition`, `lo`,
`hi`, in the zone's unit). A part must have a rating for every condition of its zone.

**What it proves**: for every part and every condition of its zone, every value the zone reaches
is within the part's rating. One condition at a time: combined limits (hot *and* humid) need
their own model.

**Report.** On a pass: the rating with the least room. On a fail: each part and condition that
does not fit, and the rating needed: `U1 microcontroller (temperature): inside the box goes down
to -20 °C, below its rated 0 °C. Fix: a part rated from -20 to 70 °C, or a milder place`.

**Inputs refused**: places with no condition at all; a rating in another unit than its
zone; a condition rated twice for one part.

Schema: [`schemas/operating-range.schema.json`](../../schemas/operating-range.schema.json);
definitions: `Englib/Practice/OperatingRange.lean`, `Englib/Cert/Practice/OperatingRange.lean`.
