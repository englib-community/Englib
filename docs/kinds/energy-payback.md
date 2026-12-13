# Energy payback certificates

| `kind` | Claim |
|---|---|
| `"energy-payback"` | a device pays back the energy spent to make it within a time, and returns at least a multiple of it over its life |

A device that cost the energy `Ein` and produces `Ey` a year pays it back in `Ein / Ey` years,
and over a life of `N` years returns `N Ey / Ein` times what it cost
(`Englib.Environmental.EnergyPayback`). The check is exact; the device returns more than it cost
exactly when it lasts at least its payback time (`EnergyPayback.returnRatio_ge_one_iff`).

**What it does not prove**: a constant yearly output (no ageing); the embodied energy, which
comes from a life cycle inventory; recycling at the end of life.

Schema: [`schemas/energy-payback.schema.json`](../../schemas/energy-payback.schema.json);
authoritative definitions: `Englib/Environmental/EnergyPayback.lean`,
`Englib/Cert/Environmental/EnergyPayback.lean`.
