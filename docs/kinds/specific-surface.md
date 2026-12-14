# Specific surface area certificates

| `kind` | Claim |
|---|---|
| `"specific-surface"` | spherical particles have at least a surface per mass, and so do any smaller ones |

A `specific-surface` certificate claims that spherical particles of radius `r` and density `ρ` have
at least a given surface per mass, and so do any smaller ones (`Englib.Nanotechnology.SurfaceArea`):
the specific surface is `3 / (ρ r)`. Units: kg/m³, m, m²/kg (or g/cm³, cm, cm²/g).

**What it does not prove**: smooth, dense spheres of one size; pores add surface and clumping hides
it. Gas adsorption (BET) measures the real surface.

Schema: [`schemas/specific-surface.schema.json`](../../schemas/specific-surface.schema.json);
authoritative definitions: `Englib/Nanotechnology/SurfaceArea.lean`,
`Englib/Cert/Nanotechnology/SpecificSurface.lean`.
