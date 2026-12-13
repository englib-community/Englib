# Risk certificates

| `kind` | Claim |
|---|---|
| `"risk"` | the chance of an accident is below a limit |

A certificate of kind `risk` gives
`parts` (largest chance of failure of each), `causes` (sets of parts, numbered from 0) and `limit`.
Schema: [`schemas/risk.schema.json`](../../schemas/risk.schema.json); definitions:
`Englib/Practice/Risk.lean`, `Englib/Cert/Practice/Risk.lean`.

**What it proves**: the chance of an accident is below a limit.
