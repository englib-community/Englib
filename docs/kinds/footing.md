# Footing certificates

| `kind` | Claim |
|---|---|
| `"footing"` | pressure and settlement of a footing within limits |

A `footing` certificate gives `width` (direction of the moment), `length`, `load`, `moment`, the
allowed `pressure`, `layers` (`thickness`, `stiffness`: lower bound) and the allowed `settlement`. Schema: [`schemas/footing.schema.json`](../../schemas/footing.schema.json);
definitions: `Englib/Civil/Geotech/Footing.lean`, `Englib/Cert/Civil/Geotech/Footing.lean`.

**What it proves**: the pressure is nowhere negative nor above `pressure`; the settlement is at most
`settlement` if no layer gets more than the largest pressure of the footing.
