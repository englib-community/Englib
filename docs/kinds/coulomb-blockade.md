# Coulomb blockade certificates

| `kind` | Claim |
|---|---|
| `"coulomb-blockade"` | an island's charging energy is at least a multiple of the thermal energy, and so for any smaller island |

A `coulomb-blockade` certificate claims that the charging energy `e² / (2 C)` of an island is at
least a multiple of the thermal energy `k_B T`, and so for any smaller island
(`Englib.Nanotechnology.CoulombBlockade`), with the exact SI values `Constants.elementaryCharge` and
`Constants.boltzmann`. Units: F, K.

**What it does not prove**: the classical charging energy; the constants are inputs and the multiple
needed is the designer's choice.

**Inputs refused**: a negative `temperature` or `ratio`.

Schema: [`schemas/coulomb-blockade.schema.json`](../../schemas/coulomb-blockade.schema.json);
authoritative definitions: `Englib/Nanotechnology/CoulombBlockade.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/Nanotechnology/CoulombBlockade.lean`.
