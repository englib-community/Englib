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
