# Line loss certificates

| `kind` | Claim |
|---|---|
| `"line-loss"` | a line delivering a power at a voltage loses at most a power, and less at a higher voltage |

A `line-loss` certificate claims that a line delivering active and reactive power at a voltage loses
at most a power (`Englib.Electrical.Power.Line`): the loss is `R (P² + Q²) / V²`, exactly, and falls
at a higher voltage. Units: ohm, W, var, V (or one consistent per-phase or per-unit set).

**What it does not prove**: a short line with series resistance and reactance; three phases add a
factor; the resistance at the working temperature.

Schema: [`schemas/line-loss.schema.json`](../../schemas/line-loss.schema.json);
authoritative definitions: `Englib/Electrical/Power/Line.lean`,
`Englib/Cert/Electrical/LineLoss.lean`.
