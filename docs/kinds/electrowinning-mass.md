# Electrowinning certificates

| `kind` | Claim |
|---|---|
| `"electrowinning-mass"` | a current plates at least a mass of metal in a time |

An `electrowinning-mass` certificate claims that a current plates at least a mass of metal in a time
(`Englib.Resources.Electrowinning`, Faraday): `e I t M / (z F)`, with the current efficiency `e`.
The Faraday constant is an input carried in the certificate. Units: A, s, g/mol, C/mol, g.

**What it does not prove**: the current efficiency measured for this cell, and the Faraday constant
given in the certificate.

Schema: [`schemas/electrowinning-mass.schema.json`](../../schemas/electrowinning-mass.schema.json);
authoritative definitions: `Englib/Resources/Electrowinning.lean`,
`Englib/Cert/Resources/Electrowinning.lean`.
