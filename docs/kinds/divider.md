# Divider certificates

| `kind` | Claim |
|---|---|
| `"divider"` | the output of a voltage divider stays in a window for every resistor value within tolerance |

A `divider` certificate gives the `supply` (V), the ranges `r1Low`–`r1High` and `r2Low`–`r2High` of the two resistors (Ω) and the output window `low`–`high` (V). Schema:
[`schemas/divider.schema.json`](../../schemas/divider.schema.json).

**What it proves**: for any resistances in their ranges the output `V R₂ / (R₁ + R₂)` lies in the window (worst case).

**Standard parts (optional).** Resistors are sold only in certain values, the E series
(IEC 60063). Add `"series": "E24"` (or E6, E12, E48, E96) to say which series you buy from.

- If the middle of a resistor's range is not a value of that series, the report warns:
  "R2 = 5 kΩ is not an E96 value (nearest: 4.99 kΩ or 5.11 kΩ)".
- With `"strict": true`, that warning becomes a refusal.
- If the output leaves the window, the refusal proposes two real parts, each with its series'
  usual tolerance: "Fix with E96 parts: R1 = 10 kΩ and R2 = 4.99 kΩ (E96, ±1%)". If no pair
  of the series fits, it tries a series with a tighter tolerance.

The series values come from a public secondary source and still have to be checked against
the standard itself (`Electronics.ESeries`).

**Inputs refused**: a range with its ends the wrong way round (`r1Low` above `r1High`, or `r2Low`
above `r2High`).
