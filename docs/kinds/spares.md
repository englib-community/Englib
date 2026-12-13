# Spares certificates

| `kind` | Claim |
|---|---|
| `"spares"` | the stocks of spare parts last a period, with the chance asked for |

Parts fail now and then, and each failed part is replaced from a stock of spares. Do the spares
last the period?

A `spares` certificate gives `timeUnit`, `period`, `target` (the chance asked for, such as
`9/10`) and `parts`. Each part has `name`, `inService` (how many the system uses), `rate`
(failures per part per time unit, 1 / MTBF) and `stock` (spares at the start).

**What it proves** (`VerifiedSpares.enough`): the chance that every stock lasts is at least the
target. The model: failures are random, at a steady rate, and independent, and there is no
refill during the period. With `m` failures expected, `s` spares last with chance
`e^(−m) · (1 + m + m²/2! + … + mˢ/s!)`. The checker uses a fraction below `e^(−m)`, so its chance
is never too high.

**Report.**
- A fail names the weakest part and the smallest stocks that pass: `not enough spares: the
  chance that every stock lasts 2 years is only 52%, less than the 90% asked for. The weakest
  part is pump seal (1.6 failures expected, 1 in stock). Fix: raise the stock of pump seal to 3
  (now 1)`.
- A pass names the parts where you could keep one spare fewer and still pass.

Schema: [`schemas/spares.schema.json`](../../schemas/spares.schema.json); definitions:
`Englib/Practice/Spares.lean`, `Englib/Cert/Practice/Spares.lean`.
