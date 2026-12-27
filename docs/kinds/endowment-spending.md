# Endowment spending certificates

| `kind` | Claim |
|---|---|
| `"endowment-spending"` | a fund growing by `g` a year and spending a share `s` each year keeps its value |

After one year a fund of value `V` is worth `V (1 + g)(1 − s)` (`Englib.Finance.Endowment.next`);
it keeps its value exactly when `(1 + g)(1 − s) ≥ 1` (`Endowment.keeps_iff`). The check is exact,
and the theorem covers any number of years (`Endowment.after`). A refusal gives the largest
share that can be spent.

**What it does not prove**: a constant return every year (real returns vary, and a bad year
can cut the fund); the return must be net of fees, and of inflation if the value is meant in
real terms. Not financial advice.

**Inputs refused**: `spending` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/endowment-spending.schema.json`](../../schemas/endowment-spending.schema.json);
authoritative definitions: `Englib/Finance/Endowment.lean`, `Englib/Cert/Finance/Endowment.lean`.
