# Bill certificates

| `kind` | Claim |
|---|---|
| `"bill"` | a bill of quantities stays within a budget |

A certificate of kind `bill` gives `quantity` and `price` (largest values, one per item) and
`budget`. Schema: [`schemas/bill.schema.json`](../../schemas/bill.schema.json); definitions:
`Englib/Building/Quantities.lean`, `Englib/Cert/Building/Quantities.lean`.

**What it proves**: a bill of quantities stays within a budget, for any quantities and prices up to the largest ones.

**Inputs refused**: a bill with no item.
