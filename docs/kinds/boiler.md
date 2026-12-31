# Boiler and turbine certificates

| `kind` | Claim |
|---|---|
| `"boiler"` | a heat power turns a steam flow of feed water into steam (IAPWS-IF97 values) |
| `"turbine"` | a steam flow through a turbine gives a shaft power (IAPWS-IF97 values) |

A `boiler` certificate gives `feedPressure`, `feedTemperature`, `steamPressure`,
`steamTemperature` (MPa, K), `flow` (kg/s), `heat` (kW) and a relative `tolerance`. A `turbine`
certificate gives `inPressure`, `inTemperature`, `outPressure`, `outTemperature`, `flow`, `power`
and `tolerance`. Schemas: [`schemas/boiler.schema.json`](../../schemas/boiler.schema.json),
[`schemas/turbine.schema.json`](../../schemas/turbine.schema.json); definitions:
`Englib/Core/Water/Balance.lean`, `Englib/Cert/Core/Water/Balance.lean`.

**What it proves**: the water states are in range (liquid feed water in region 1, steam in region 2
of IAPWS-IF97), and flow times enthalpy difference is within the tolerance of the heat or power.
A `turbine` must also pass the **second law**: the entropy of the steam may not fall (Englib
bounds it exactly; see `Core.Water.Entropy`). Wet steam is handled by `wet-turbine`. Heat losses
are not modelled.

<!-- validity -->
**Range of validity** (`turbine`). The numbers `inPressure`, `inTemperature`, `outPressure`, `outTemperature` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
