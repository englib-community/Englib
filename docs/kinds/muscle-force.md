# Muscle force certificates

| `kind` | Claim |
|---|---|
| `"muscle-force"` | holding a weight needs at most a muscle force, and the joint carries at most that force less the weight |

A `muscle-force` certificate claims that holding a weight `W` at the distance `b` from a joint, with
a muscle attached at the distance `a`, needs at most a given muscle force
(`Englib.Biomedical.Biomechanics`): the balance of turning gives `M = W b / a`, and the joint then
carries `M − W`. Units: N, one length unit for both distances.

**What it does not prove**: a static lever with one muscle and parallel forces, no acceleration; the
weight of the limb itself counts only if included in the weight with its own arm.

**Inputs refused**: a negative `weight` or `loadArm`.

Schema: [`schemas/muscle-force.schema.json`](../../schemas/muscle-force.schema.json);
authoritative definitions: `Englib/Biomedical/Biomechanics.lean`,
`Englib/Cert/Biomedical/Muscle.lean`.
