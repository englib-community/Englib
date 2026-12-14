# Mooring wind load certificates

| `kind` | Claim |
|---|---|
| `"mooring-wind"` | wind pushes a moored ship with at most a force, and so in any lighter wind |

A `mooring-wind` certificate claims that wind pushes a moored ship with at most a force, and so in
any lighter wind (`Englib.Maritime.Mooring`): `C ρ A v² / 2`. Units: kg/m³, m², m/s, N.

**What it does not prove**: steady wind and one coefficient; gusts, current and waves add loads, and
the capacity comes from the mooring design.

Schema: [`schemas/mooring-wind.schema.json`](../../schemas/mooring-wind.schema.json);
authoritative definitions: `Englib/Maritime/Mooring.lean`,
`Englib/Cert/Maritime/MooringWind.lean`.
