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

<!-- validity -->
**Range of validity** (`mooring-wind`). The numbers `coefficient`, `wind` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
