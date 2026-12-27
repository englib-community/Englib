# Stiff tie mass certificates

| `kind` | Claim |
|---|---|
| `"stiff-tie-mass"` | a tie with a given stiffness weighs at most a mass, in this material and in any with a lower density-to-modulus ratio |

A `stiff-tie-mass` certificate claims that a tie (a rod in tension) of length `L` with the stiffness
`k` weighs at most a given mass in a material of density `ρ` and modulus `E`, and so in every
material with a lower `ρ / E` (`Englib.Automotive.Lightweight`): the mass is `ρ k L² / E`. Units: SI
(kg/m³, Pa, N/m, m, kg).

**What it does not prove**: a straight tie in tension, linear elastic. Strength, buckling under
reversed loads and the joints are other checks.

**Inputs refused**: a negative `density`.

Schema: [`schemas/stiff-tie-mass.schema.json`](../../schemas/stiff-tie-mass.schema.json);
authoritative definitions: `Englib/Automotive/Lightweight.lean`,
`Englib/Cert/Automotive/TieMass.lean`.
