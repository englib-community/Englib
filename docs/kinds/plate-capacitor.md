# Plate capacitor certificates

| `kind` | Claim |
|---|---|
| `"plate-capacitor"` | two parallel plates hold at least a capacitance |

A `plate-capacitor` certificate claims that two parallel plates hold at least a capacitance
(`Englib.Electrical.Electromagnetics`): `C = ε A / d`, and half the gap doubles it. Units: F/m, m²,
m, F.

**What it does not prove**: plates large against the gap (fringing adds capacitance), the
permittivity at the working frequency and temperature.

Schema: [`schemas/plate-capacitor.schema.json`](../../schemas/plate-capacitor.schema.json);
authoritative definitions: `Englib/Electrical/Electromagnetics.lean`,
`Englib/Cert/Electrical/PlateCapacitor.lean`.
