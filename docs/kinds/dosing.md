# Dosing certificates

| `kind` | Claim |
|---|---|
| `"dosing"` | repeated doses stay between two concentrations (not medical advice) |

A certificate of kind `dosing` gives
`dose`, `keepLow`, `keepHigh`, `after`, `low`, `high`.
Schema: [`schemas/dosing.schema.json`](../../schemas/dosing.schema.json); definitions:
`Englib/Biomedical/Dosing.lean`, `Englib/Cert/Biomedical/Dosing.lean`.

**What it proves**: repeated doses stay between two concentrations (not medical advice).

<!-- validity -->
**Range of validity** (`dosing`). The numbers `dose`, `keepLow`, `keepHigh` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
