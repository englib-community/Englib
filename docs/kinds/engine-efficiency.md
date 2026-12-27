# Engine efficiency certificates

| `kind` | Claim |
|---|---|
| `"engine-efficiency"` | an engine has at least an efficiency, and so does any engine burning less fuel per kWh |

An `engine-efficiency` certificate claims that an engine with a specific fuel consumption `b`
(g/kWh) on a fuel of heating value `H` (MJ/kg) has at least a given efficiency, and so does every
engine that burns less fuel per kWh (`Englib.Automotive.FuelUse`): the efficiency is `3600 / (b H)`.
Units: g/kWh, MJ/kg (that is kJ/g), a fraction.

**What it does not prove**: the specific consumption at one operating point and the lower heating
value of the fuel used are inputs; the efficiency at other loads differs.

**Inputs refused**: data that give an efficiency above 1 (often a wrong unit).

Schema: [`schemas/engine-efficiency.schema.json`](../../schemas/engine-efficiency.schema.json);
authoritative definitions: `Englib/Automotive/FuelUse.lean`,
`Englib/Cert/Automotive/EngineEfficiency.lean`.
