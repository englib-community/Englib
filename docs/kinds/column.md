# Column certificates

| `kind` | Claim |
|---|---|
| `"column"` | a distillation column has enough ideal stages |

A certificate of kind `column` gives
`volatility`, `reflux`, `feed`, `top`, `share`, `above`, `stages`.
Schema: [`schemas/column.schema.json`](../../schemas/column.schema.json); definitions:
`Englib/Chemical/Distillation.lean`, `Englib/Cert/Chemical/Distillation.lean`.

**What it proves**: a distillation column has enough ideal stages.

<!-- validity -->
**Range of validity** (`column`). The numbers `volatility` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
