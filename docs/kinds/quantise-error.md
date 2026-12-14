# Quantisation error certificates

| `kind` | Claim |
|---|---|
| `"quantise-error"` | rounding samples to a step keeps every sample within a tolerance |

A `quantise-error` certificate claims that rounding samples to a step keeps every sample within a
tolerance (`Englib.Communications.Signal.Digital`): rounding to the nearest multiple of `s` errs by
at most `s / 2`. Units: the signal's unit.

**What it does not prove**: rounding to the nearest step over an unlimited range; clipping at full
scale and noise are other checks.

Schema: [`schemas/quantise-error.schema.json`](../../schemas/quantise-error.schema.json);
authoritative definitions: `Englib/Communications/Signal/Digital.lean`,
`Englib/Cert/Communications/QuantiseError.lean`.
