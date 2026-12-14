# Load power certificates

| `kind` | Claim |
|---|---|
| `"load-power"` | a source with an internal resistance gives a load at least a power |

A `load-power` certificate claims that a source with an internal resistance gives a load at least a
power (`Englib.Electrical.Circuits.MaxPower`): `V² R / (r + R)²`, never more than `V² / (4 r)`.
Units: V, ohm, W.

**What it does not prove**: a linear source with constant internal resistance; reactive loads need
complex impedances.

Schema: [`schemas/load-power.schema.json`](../../schemas/load-power.schema.json);
authoritative definitions: `Englib/Electrical/Circuits/MaxPower.lean`,
`Englib/Cert/Electrical/LoadPower.lean`.
