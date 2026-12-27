# Hazard certificates

| `kind` | Claim |
|---|---|
| `"hazard"` | the hazard index of several chemicals at a site is at most 1 |

A `hazard` certificate gives one `conc` and one `rfd` (reference dose) per chemical, and the exposure: `intake`, `frequency`, `duration`, `bodyWeight`, `averaging`. Schema:
[`schemas/hazard.schema.json`](../../schemas/hazard.schema.json).

**What it proves**: the sum of the hazard quotients is at most 1, also for any lower concentrations. It screens a site; it does not prove that the site is safe.

**Inputs refused**: a negative `conc`.
