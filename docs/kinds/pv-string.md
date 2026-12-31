# Solar string certificates

| `kind` | Claim |
|---|---|
| `"pv-string"` | a solar string stays below the inverter limit on the coldest day |

A `pv-string` certificate gives `inverterMax` (V), `voc` (V, one module at `tref`), `beta` (1/K),
`tref` and `tmin` (°C) and `modules` (a whole number). Schema:
[`schemas/pv-string.schema.json`](../../schemas/pv-string.schema.json).

**What it proves**: at any cell temperature from `tmin` up, the string voltage stays below the
limit (the voltage of silicon modules rises as they get colder). When it fails, the checker says how
many modules fit.

<!-- validity -->
**Range of validity** (`pv-string`). The numbers `beta`, `tmin` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
