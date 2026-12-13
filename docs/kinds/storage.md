# Storage certificates

| `kind` | Claim |
|---|---|
| `"storage"` | solar panels and a battery meet a demand |

A `storage` certificate gives the efficiencies `into` and `out` of a battery, its energies `start`,
`reserve` and `capacity`, the limits `maxCharge`, `maxDischarge`, `maxBought` per step, and `hours`
(`solar`, `demand`, `bought`, `charge`, `discharge`). Schema: [`schemas/storage.schema.json`](../../schemas/storage.schema.json);
definitions: `Englib/Electrical/Power/Storage.lean`, `Englib/Cert/Electrical/Power/Storage.lean`.

**What it proves**: the demand is met at every step if the forecasts are cautious; the battery stays
between reserve and capacity, and ends at least as full as it started.
