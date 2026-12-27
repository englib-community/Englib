# Uncertainty-budget certificates

| `kind` | Claim |
|---|---|
| `"uncertainty-budget"` | the uncertainty of a measurement is within what it needs |

A measurement is never exact. Each source of error (the reference, the instrument's resolution,
the temperature, repeated readings) adds a *standard uncertainty* `u`. Independent sources add
up as `√(Σ (c u)²)`, where `c` (`sensitivity`, default 1) says how much the result moves per unit
of that source. The *expanded uncertainty* multiplies this by a coverage factor `k` (2 gives
about 95%). This is the usual GUM method.

An `uncertainty-budget` certificate gives `quantity`, `unit`, `coverage` (`k`), `limit` (the
largest expanded uncertainty allowed) and `sources` (`name`, `u`, optional `sensitivity`). A
rule like "the uncertainty is at most a quarter of the tolerance" is `limit` = tolerance / 4.

**What it proves**: `k √(Σ (c u)²) ≤ limit`. It is checked on squares, so it is exact.

**Report.** On a pass: the expanded uncertainty and the share of the biggest sources. On a
fail, also the source to improve and its target: `Fix: bring repeatability down to 0.0037 (now
0.004), the others as they are`.

**Inputs refused**: a `coverage` that is not positive (with 0, the expanded uncertainty would be
0).

Schema: [`schemas/uncertainty-budget.schema.json`](../../schemas/uncertainty-budget.schema.json);
definitions: `Englib/Practice/UncertaintyBudget.lean`,
`Englib/Cert/Practice/UncertaintyBudget.lean`.
