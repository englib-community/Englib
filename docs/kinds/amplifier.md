# Amplifier certificates

| `kind` | Claim |
|---|---|
| `"amplifier"` | the gain of an amplifier with feedback stays within limits |

A certificate of kind `amplifier` gives
`alone`, `rLow`, `rHigh`, `sLow`, `sHigh`, `low`, `high`.
Schema: [`schemas/amplifier.schema.json`](../../schemas/amplifier.schema.json); definitions:
`Englib/Electronics/Amplifier.lean`, `Englib/Cert/Electronics/Amplifier.lean`.

**What it proves**: the gain of an amplifier with feedback stays within limits.
