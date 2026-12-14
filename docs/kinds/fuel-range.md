# Fuel range certificates

| `kind` | Claim |
|---|---|
| `"fuel-range"` | a ship goes at least a distance on its fuel, and so with any lower consumption |

A `fuel-range` certificate claims that a ship goes at least a distance on its fuel, and so with any
lower consumption (`Englib.Maritime.Endurance`): `v F / c`. Units: kn, t, t/h, nmi.

**What it does not prove**: constant speed and consumption; weather, fouling and the reserve shorten
the real range.

Schema: [`schemas/fuel-range.schema.json`](../../schemas/fuel-range.schema.json);
authoritative definitions: `Englib/Maritime/Endurance.lean`,
`Englib/Cert/Maritime/FuelRange.lean`.
