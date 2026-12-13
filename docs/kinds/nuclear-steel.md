# Pressure equipment certificates

| `kind` | Claim |
|---|---|
| `"nuclear-steel"` | a steel respects the rule of a country |
| `"main-circuit"` | a main circuit in service respects the rule of a country |

`nuclear-steel`: `country`, `law`, `elongation` (fraction), `impact` (J), `strength` (MPa).
`main-circuit`: `country`, `law`, `design`, `allowed`, `reached2`, `reached3`,
`reached3Degraded` and `test` (pressures above atmosphere, same unit), `years`, `flaws`
(load factors). Schemas: [`schemas/nuclear-steel.schema.json`](../../schemas/nuclear-steel.schema.json),
[`schemas/main-circuit.schema.json`](../../schemas/main-circuit.schema.json); definitions:
`Englib/Resources/Nuclear/PressureEquipment.lean`,
`Englib/Cert/Resources/Nuclear/PressureEquipment.lean`.

Transcribed so far: `FR`, `arrete-2015-12-30-n1-ferritic-v1` and `arrete-1999-11-10-v1`. The scope
of these rules, the measurements, inspections and other duties remain evidence.
