# Confinement energy certificates

| `kind` | Claim |
|---|---|
| `"confinement-energy"` | a level of a particle in a box is at most an energy, and so in any wider box |

A `confinement-energy` certificate claims that a level of a particle in a box is at most an energy,
and so in any wider box (`Englib.Nanotechnology.SizeEffects`): `n² h² / (8 m L²)`, with the exact SI
value `Constants.planck`. Units: kg, m, J.

**What it does not prove**: an infinitely deep one-dimensional box, with the effective mass and
Planck's constant as inputs.

Schema: [`schemas/confinement-energy.schema.json`](../../schemas/confinement-energy.schema.json);
authoritative definitions: `Englib/Nanotechnology/SizeEffects.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/Nanotechnology/ConfinementEnergy.lean`.
