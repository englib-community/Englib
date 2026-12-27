# Current loop load certificates

| `kind` | Claim |
|---|---|
| `"loop-load"` | a 4–20 mA loop can drive its full-scale current through the loop resistance |

A `loop-load` certificate claims that a 4–20 mA loop can drive its full-scale current through the
loop resistance (`Englib.Electronics.CurrentLoop`): the largest resistance is `(Vs − Vmin) / I₁`,
for the supply `Vs`, the least voltage the transmitter needs `Vmin` and the full-scale current `I₁`.
Units: V, mA, kΩ.

**What it does not prove**: the loop resistance includes wiring, receivers and barriers; the
full-scale current covers the over-range and alarm currents used.

**Inputs refused**: a negative `minVoltage` or `loop`.

Schema: [`schemas/loop-load.schema.json`](../../schemas/loop-load.schema.json);
authoritative definitions: `Englib/Electronics/CurrentLoop.lean`,
`Englib/Cert/Electronics/LoopLoad.lean`.
