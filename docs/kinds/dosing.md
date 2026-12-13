# Dosing certificates

| `kind` | Claim |
|---|---|
| `"dosing"` | repeated doses stay between two concentrations (not medical advice) |

A certificate of kind `dosing` gives
`dose`, `keepLow`, `keepHigh`, `after`, `low`, `high`.
Schema: [`schemas/dosing.schema.json`](../../schemas/dosing.schema.json); definitions:
`Englib/Biomedical/Dosing.lean`, `Englib/Cert/Biomedical/Dosing.lean`.

**What it proves**: repeated doses stay between two concentrations (not medical advice).
