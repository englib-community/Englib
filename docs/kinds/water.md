# Water certificates

| `kind` | Claim |
|---|---|
| `"water"` | a water or steam state agrees with IAPWS-IF97, inside its range |

A certificate of kind `water` gives `phase` (`"liquid"` or `"steam"`), `pressure` (MPa),
`temperature` (K), `enthalpy` (kJ/kg), `volume` (m³/kg) and a relative `tolerance`.
Schema: [`schemas/water.schema.json`](../../schemas/water.schema.json); definitions:
`Englib/Core/Water.lean`, `Englib/Cert/Core/Water.lean`.

**What it proves**: the point is in region 1 (liquid) or region 2 (steam) of IAPWS-IF97, and the
two values agree with the formulas of the release within the tolerance. Points of regions 3 and 5,
or too close to boiling, are refused.
