# Lithography resolution certificates

| `kind` | Claim |
|---|---|
| `"lithography-resolution"` | an exposure tool prints a feature size with at least a depth of focus, and so does any shorter wavelength |

A `lithography-resolution` certificate claims that an exposure tool prints a feature size and keeps
at least a depth of focus (`Englib.Manufacturing.Lithography`): the resolution is `k₁ λ / NA` and
the depth of focus `k₂ λ / NA²`. Units: nm.

**What it does not prove**: the Rayleigh scaling with process factors measured for this process and
resist; overlay, roughness and dose are other checks.

**Inputs refused**: a negative `k2` or `wavelength`.

Schema: [`schemas/lithography-resolution.schema.json`](../../schemas/lithography-resolution.schema.json);
authoritative definitions: `Englib/Manufacturing/Lithography.lean`,
`Englib/Cert/Manufacturing/LithographyResolution.lean`.
