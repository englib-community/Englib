# Froude scale model certificates

| `kind` | Claim |
|---|---|
| `"froude-model"` | a scale model runs at the speed that keeps the Froude number of the full-size flow |

A `froude-model` certificate claims that a scale model (of a ship, a spillway, a wave basin) runs at
the speed that keeps the Froude number of the full-size flow: with the length scale `s` (model over
full size), the model speed `v_m` satisfies `v_m² = s v_p²` (`Englib.OtherEngineering.Similitude`),
and times scale by `√s`. Units: one speed unit for both speeds; the length scale has none.

**What it does not prove**: Froude similarity only: viscous (Reynolds) and surface-tension effects
do not scale with it, and the method of the test basin corrects for them.

Schema: [`schemas/froude-model.schema.json`](../../schemas/froude-model.schema.json);
authoritative definitions: `Englib/OtherEngineering/Similitude.lean`,
`Englib/Cert/OtherEngineering/FroudeModel.lean`.
