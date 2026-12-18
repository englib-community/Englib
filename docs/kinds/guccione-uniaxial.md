# Guccione law: uniaxial fibre stretch of an incompressible block

| `kind` | Claim |
|---|---|
| `"guccione-uniaxial"` | the nominal stress a mechanics code gives for a block of Guccione material stretched along its fibres is the exact incompressible one |

A block of incompressible Guccione material (the law of the cardiac mechanics benchmark of Land
et al., Proc. R. Soc. A 471 (2015) 20150641; see [`guccione-stress`](guccione-stress.md)) is
stretched by `λ` along its fibres, its lateral faces free of traction. The deformation is
homogeneous, `F = diag(λ, μ, μ)` with `μ² = 1/λ` (`J = 1`), so the equilibrium equations hold
trivially. With the total stress `T = ∂W/∂E + T_a e₁e₁ᵀ − p C⁻¹`, the pressure `p = T^p₂₂ / λ`
frees the lateral faces, and the nominal fibre stress (force per reference area) is

  `P = λ C e^Q (b_f E₁₁ − b_t E₂₂ / λ³) + λ T_a`,  `E₁₁ = (λ² − 1)/2`,  `E₂₂ = (1/λ − 1)/2`,
  `Q = b_f E₁₁² + 2 b_t E₂₂²`.

Englib proves this (`Englib.Biomedical.Guccione`: `strain_stretch`, `volume_stretch`,
`uniaxial_free`, `nominal_eq`). Everything but `e^Q` is rational, and `e^Q` has proved
rational bounds, so the checker computes the exact answer with an error far below any useful
tolerance.

```json
{ "kind": "guccione-uniaxial",
  "material": {"C": {"num": 2, "den": 1}, "bf": {"num": 8, "den": 1},
               "bt": {"num": 2, "den": 1}, "bfs": {"num": 4, "den": 1}},
  "activeTension": {"num": 60, "den": 1},
  "tolerance": {"num": 1, "den": 1000},
  "points": [ { "stretch": {"num": 11, "den": 10}, "nominalStress": {...} } ] }
```

It is the first test of a mechanics code: a homogeneous problem that any mesh should solve up
to the solver tolerance. A quasi-incompressible formulation (a volumetric penalty `κ (J − 1)`)
differs from the exact answer by about `1/κ`: the test measures how stiff the penalty must be.

**What it proves** (`Cert.VerifiedGuccioneUniaxial.stress_within`): every claimed stress is
within the tolerance of `λ T₁₁` for the incompressible law with the pressure that frees the
lateral faces.

**What it does not prove**: the stresses are those of the code (the checker trusts them); the
fibres must lie along the stretch; other boundary conditions (a clamped face, shear) give other
answers; a passed test does not verify the code's handling of geometry, pressure loads or fibre
fields, which the benchmark problems of Land et al. test.

**Example**: `examples/python/guccione_uniaxial_test.py`: a penalty code with
`κ = 10⁴` kPa passes, also with the active tension of problem 3 (60 kPa); with `κ = 10` kPa
(`J` reaches 1.024) it is refused.

Schema: [`schemas/guccione-uniaxial.schema.json`](../../schemas/guccione-uniaxial.schema.json);
authoritative definitions: `Englib/Biomedical/Guccione.lean`,
`Englib/Cert/Biomedical/GuccioneStress.lean`.
