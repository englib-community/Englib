# Shaft strength certificates

| `kind` | Claim |
|---|---|
| `"shaft-strength"` | the von Mises stress of a round shaft under bending, torsion and axial force is within the allowed stress at every point of every section listed |

A `shaft-strength` certificate gives the `allowed` stress and the `sections` of a round shaft,
solid or hollow: `outer` and `inner` diameters (`inner` 0 or left out for a solid shaft), the
`axial` force (positive in tension, may be left out), the `bending` moment and the `torque` at
that section, and optionally a `name`. Any consistent units: for example mm, N, N·mm and MPa.

**What it proves**: at every point of each section (every distance from the axis, every angle),
the normal stress `σ = N/A + M r cos θ / I` and the shear stress `τ = T r / J` of the elastic beam
model satisfy `σ² + 3 τ² ≤ σₐ²`: the von Mises stress is at most the allowed stress. The checker
uses the lower bound 3.141592 of `π` (proved in Mathlib), so the test is exact and safe-sided.

**What it does not prove**: that the loads are right, that the allowed stress fits the material
(it is the user's: for example a yield stress divided by a factor they choose), nor anything
about stress concentrations at shoulders, keyways and grooves, shear from transverse forces,
fatigue, deflection or vibration. A refusal names the section, how far its stress goes beyond
the allowed one, and the outer diameter that would pass.

Schema: [`schemas/shaft-strength.schema.json`](../../schemas/shaft-strength.schema.json);
authoritative definitions: `Englib/Mechanical/Strength/ShaftStress.lean`,
`Englib/Cert/Mechanical/Strength/ShaftStress.lean`.
