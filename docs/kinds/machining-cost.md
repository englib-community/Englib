# Machining cost certificates

| `kind` | Claim |
|---|---|
| `"machining-cost"` | cutting at a speed costs at most an amount per part, and so does the best speed |

A `machining-cost` certificate claims that cutting at a speed costs at most an amount per part, and
so does the best speed (`Englib.Manufacturing.Machining`): the cost is `a / v + b vᵏ`, time cost
falling with the speed and tool cost rising with it (Taylor's tool life). Units: currency per part;
`a` and `b` carry the speed unit.

**What it does not prove**: Taylor's tool life with constants fitted for this tool and material;
surface finish and machine power are other checks.

**Inputs refused**: a negative `timeCost`.

Schema: [`schemas/machining-cost.schema.json`](../../schemas/machining-cost.schema.json);
authoritative definitions: `Englib/Manufacturing/Machining.lean`,
`Englib/Cert/Manufacturing/MachiningCost.lean`.

<!-- validity -->
**Range of validity** (`machining-cost`). The numbers `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
