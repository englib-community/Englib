# Switching power certificates

| `kind` | Claim |
|---|---|
| `"switching-power"` | a digital chip uses at most a dynamic power |

A `switching-power` certificate claims that a digital chip uses at most a dynamic power
(`Englib.Electronics.Switching`): `a C V² f`, for the activity `a`, the switched capacitance `C`,
the supply `V` and the clock `f`. Units: F, V, Hz, W.

**What it does not prove**: dynamic power only: leakage and short-circuit currents add to it; the
activity factor comes from simulating the workload.

**Inputs refused**: a negative `activity`, `capacitance` or `frequency`.

Schema: [`schemas/switching-power.schema.json`](../../schemas/switching-power.schema.json);
authoritative definitions: `Englib/Electronics/Switching.lean`,
`Englib/Cert/Electronics/SwitchingPower.lean`.
