# Wet steam certificates

| `kind` | Claim |
|---|---|
| `"wet-steam"` | the enthalpy of wet steam (IAPWS-IF97 on the saturation line) |
| `"wet-turbine"` | a steam flow through a turbine with a wet outlet gives a shaft power |

A `wet-steam` certificate gives `temperature` (K), `dryness` (share of steam by mass, 0 to 1),
`enthalpy` (kJ/kg) and an absolute `tolerance` (kJ/kg). A `wet-turbine` certificate gives
`inPressure`, `inTemperature`, `outTemperature`, `outDryness`, `flow`, `power` and a relative
`tolerance`. Schemas: [`schemas/wet-steam.schema.json`](../../schemas/wet-steam.schema.json),
[`schemas/wet-turbine.schema.json`](../../schemas/wet-turbine.schema.json); definitions:
`Englib/Core/Water/Wet.lean`, `Englib/Core/Water/Balance.lean`, and their `Cert` files.

**What it proves**: the enthalpy (or the power) agrees with IAPWS-IF97 within the tolerance. The
saturation pressure is not a rational number; it is bounded between two rationals, and a proved
Lipschitz bound turns that into exact bounds of the enthalpy (about 10⁻¹² kJ/kg wide). Covered from
273.15 K to 623.15 K. A `wet-turbine` must also pass the second law: the entropy of the steam
may not fall.

<!-- validity -->
**Range of validity** (`wet-turbine`). The numbers `inPressure`, `inTemperature`, `outTemperature` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
