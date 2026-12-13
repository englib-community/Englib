# Trade-off certificates

| `kind` | Claim |
|---|---|
| `"trade-off"` | no option beats the chosen one on every point |

Several options are scored on the same criteria: cost, mass, flow. One option *beats* another
when it is as good or better on every criterion, and strictly better on at least one. Nobody
should choose an option that another one beats, unless the list is missing a criterion.

A `trade-off` certificate gives `criteria` (each with a `name`, an optional `unit`, and
`better`: `lower` or `higher`), `options` (each with a `name` and one value per criterion, in
the same order), and the `chosen` option's name.

**What it proves** (`VerifiedTradeOff.not_beaten`): no option beats the chosen one.

**What it does not prove**: that the chosen option is the right one. Picking among options that
are not beaten depends on what matters most, and that is a human decision.

**Report.**
- A refusal names an option that beats the chosen one, with the numbers side by side: `"pump
  B" is beaten by "pump D": "pump D" is as good or better on every point (cost 1400 vs 1500 EUR,
  flow 55 vs 55 m3/h, power 6 vs 6 kW) and better on cost. Fix: choose "pump D", or add the
  criterion that makes "pump B" the better choice`.
- A pass names the criteria where the chosen option is the best of all, or says it is a
  compromise.

Schema: [`schemas/trade-off.schema.json`](../../schemas/trade-off.schema.json); definitions:
`Englib/Practice/TradeOff.lean`, `Englib/Cert/Practice/TradeOff.lean`.
