# Coulomb blockade certificates

| `kind` | Claim |
|---|---|
| `"coulomb-blockade"` | an island's charging energy is at least a multiple of the thermal energy, and so for any smaller island |

A `coulomb-blockade` certificate claims that the charging energy `e² / (2 C)` of an island is at
least a multiple of the thermal energy `k_B T`, and so for any smaller island
(`Englib.Nanotechnology.CoulombBlockade`). The elementary charge and Boltzmann's constant are inputs
carried in the certificate. Units: C, F, J/K, K.

**What it does not prove**: the classical charging energy; the constants are inputs and the multiple
needed is the designer's choice.

Schema: [`schemas/coulomb-blockade.schema.json`](../../schemas/coulomb-blockade.schema.json);
authoritative definitions: `Englib/Nanotechnology/CoulombBlockade.lean`,
`Englib/Cert/Nanotechnology/CoulombBlockade.lean`.
