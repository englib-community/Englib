# Bioprinting nozzle shear certificates

| `kind` | Claim |
|---|---|
| `"bioprint-shear"` | cells pushed through a printing nozzle feel at most a wall shear stress |

A `bioprint-shear` certificate claims that cells pushed through a printing nozzle feel at most a
wall shear stress (`Englib.Biomedical.Bioprinting`): for a Newtonian ink in a round nozzle, `τ = 4 μ
Q / (π r³)`, bounded here with an exact lower bound on π. Units: Pa·s, m³/s, m, Pa.

**What it does not prove**: a Newtonian ink in a long round nozzle; the shear the cells survive
comes from tests on these cells.

Schema: [`schemas/bioprint-shear.schema.json`](../../schemas/bioprint-shear.schema.json);
authoritative definitions: `Englib/Core/Elementary/Trig.lean`,
`Englib/Cert/Biomedical/BioprintShear.lean`.

<!-- validity -->
**Range of validity** (`bioprint-shear`). The numbers `viscosity`, `flow` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
