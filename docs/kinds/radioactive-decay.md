# Radioactive-decay certificates

| `kind` | Claim |
|---|---|
| `"radioactive-decay"` | after a wait, radioactive substances are below a limit |

A radioactive substance halves every *half-life*. Waste, a used part or a plant being taken
apart holds several substances. It may be handled or released once their total is below a limit.

A `radioactive-decay` certificate gives `unit` (of the amounts, e.g. `Bq`), `timeUnit`, `wait`,
`limit` and `substances` (`name`, `amount` at the start, `halfLife`).

**What it proves**: after `wait`, the total `Σ A₀ · 2^(−wait/T)` is at most `limit`.

**On the safe side.** The checker counts only whole half-lives. It may count up to twice what is
really left, so a borderline design can be refused. The wait it proposes can be up to one
half-life longer than needed.

**Report.** The amount left, the substance that makes most of it and, on a fail, the shortest
wait that passes: `most of it is Co-60 (67.6%). Fix: wait at least 60.2 years`.

Not covered: substances made by the decay of others (decay chains).

**Decay heat.** The same kind checks that a reactor's decay heat has fallen below what its
cooling removes. Give each group's heat at shutdown as its `amount` (for example in kW), its
half-life, and the cooling capacity as `limit`. Englib has no built-in decay-heat groups: take
them from a named standard. The example `valid_decay_heat_cooling.json` uses made-up numbers.

**Pollutants.** The same kind also checks a pollutant that breaks down at a steady rate: give
its half-life, the amount at the start and the limit.

Schema: [`schemas/radioactive-decay.schema.json`](../../schemas/radioactive-decay.schema.json);
definitions: `Englib/Resources/Nuclear/Decay.lean`, `Englib/Cert/Resources/Nuclear/Decay.lean`.
