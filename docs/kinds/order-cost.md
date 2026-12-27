# Order quantity cost certificates

| `kind` | Claim |
|---|---|
| `"order-cost"` | ordering a quantity at a time costs at most an amount per year in ordering and holding |

An `order-cost` certificate claims that ordering a quantity `Q` at a time costs at most a given
amount per year in ordering and holding (`Englib.Manufacturing.Inventory`): the cost is `D S / Q + H
Q / 2` for the yearly demand `D`, the cost `S` of one order and the holding cost `H` per unit and
year. It is never below `H q`, reached at the economic order quantity `q`. Units: units per year,
currency per order, currency per unit and year, units, currency per year.

**What it does not prove**: steady demand, instant delivery, no shortages and no quantity discounts;
the price of the goods is not part of the cost.

**Inputs refused**: a negative `demand`, `orderCost` or `holdingCost`.

Schema: [`schemas/order-cost.schema.json`](../../schemas/order-cost.schema.json);
authoritative definitions: `Englib/Manufacturing/Inventory.lean`,
`Englib/Cert/Manufacturing/OrderCost.lean`.
