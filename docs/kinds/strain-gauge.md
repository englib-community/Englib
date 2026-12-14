# Strain gauge certificates

| `kind` | Claim |
|---|---|
| `"strain-gauge"` | a gauge's resistance change gives a strain, and that strain gives back the change |

A `strain-gauge` certificate claims that a gauge's resistance change gives a strain
(`Englib.OtherEngineering.StrainGauge`): `ε = ΔR / (F R)`, and the gauge would change by exactly
`ΔR` under it. Units: Ω; strain and gauge factor have none.

**What it does not prove**: a linear gauge and small strains; temperature and transverse sensitivity
are corrected separately.

Schema: [`schemas/strain-gauge.schema.json`](../../schemas/strain-gauge.schema.json);
authoritative definitions: `Englib/OtherEngineering/StrainGauge.lean`,
`Englib/Cert/OtherEngineering/StrainGauge.lean`.
