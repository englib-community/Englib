# Submersible ballast certificates

| `kind` | Claim |
|---|---|
| `"ballast-capacity"` | the ballast tanks of a submersible can make it hang still under water, and need no more in less dense water |

A `ballast-capacity` certificate claims that the ballast tanks of a submersible (a submarine, an
underwater vehicle) can make it hang still under water: the ballast needed, `ρ V − m`, is between 0
and the capacity, and in any less dense water it needs no more (`Englib.Maritime.Submersible`).
Units: kg/m³, m³, kg.

**What it does not prove**: a rigid hull whose volume does not change at depth; trim, free surface
in the tanks and the rules for the craft are other checks.

Schema: [`schemas/ballast-capacity.schema.json`](../../schemas/ballast-capacity.schema.json);
authoritative definitions: `Englib/Maritime/Submersible.lean`,
`Englib/Cert/Maritime/Ballast.lean`.
