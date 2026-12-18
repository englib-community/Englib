# Guccione law stress

| `kind` | Claim |
|---|---|
| `"guccione-stress"` | the passive stress (and strain energy) a code gives at some deformations is that of the Guccione law of myocardium |

The Guccione law (Guccione et al., J. Biomech. Eng. 113 (1991) 42–55) is the passive law of
the cardiac mechanics benchmark of Land et al. (Proc. R. Soc. A 471 (2015) 20150641,
Eqs. (2.4)–(2.5)):

  `W = (C / 2) (e^Q − 1)`,
  `Q = b_f E₁₁² + b_t (E₂₂² + E₃₃² + E₂₃² + E₃₂²) + b_fs (E₁₂² + E₂₁² + E₁₃² + E₃₁²)`,

with `E = (Fᵀ F − I) / 2` in fibre coordinates (`e₁` along the fibres). Englib proves that its
stress is `S_ij = ∂W/∂E_ij = C e^Q B_ij E_ij`, `B_ij` the coefficient of `E_ij²` in `Q`
(`Englib.Biomedical.Guccione.hasDerivAt_W`).

The certificate is a unit test of a material routine: at a few material points it gives `F`, the
stress `S` the code computes, and optionally `W`. The checker computes `E`, `Q` and the stress
itself, with proved bounds of the exponential, and checks every component within `tolerance`.
An optional `activeTension` `T_a` adds the active stress `T_a f fᵀ` of Land et al. (2015,
Eq. (2.13); 60 kPa in problem 3) to the fibre component.
Benchmark parameters: problems 1 and 3, `C = 2` kPa, `b_f = 8`, `b_t = 2`, `b_fs = 4`;
problem 2, `C = 10` kPa, all `b = 1` (`LAND_2015_GUCCIONE` in the Python helpers).

```json
{ "kind": "guccione-stress",
  "material": {"C": {"num": 2, "den": 1}, "bf": {"num": 8, "den": 1},
               "bt": {"num": 2, "den": 1}, "bfs": {"num": 4, "den": 1}},
  "tolerance": {"num": 1, "den": 1000000000},
  "points": [ { "F": [[...], [...], [...]], "S": [[...], [...], [...]], "W": {...} } ] }
```

**What it proves** (`Cert.VerifiedGuccione.stress_within`, `energy_within`): every claimed
`S_ij` is within the tolerance of the derivative of `W` along `E_ij` at the strain of the given
`F`, plus the active tension, and every claimed `W` within the tolerance of `W`.

**What it does not prove**: `F` and `S` are those of the code at its points (the checker trusts
them); the pressure or volumetric term of an incompressible or nearly incompressible
formulation is not part of the law and is not checked here (see
[`guccione-uniaxial`](guccione-uniaxial.md) for a test that includes it); an active tension
model is not covered, only a given `T_a`; `F` must be in fibre coordinates. The derivative treats the nine components of `E`
as independent, as Eq. (2.5) does; a code that writes `Q` with engineering shear strains has
other constants and is refused.

**Example**: `examples/python/guccione_material_test.py` (problem 1 parameters; a routine using
engineering shear strains is refused).

Schema: [`schemas/guccione-stress.schema.json`](../../schemas/guccione-stress.schema.json);
authoritative definitions: `Englib/Biomedical/Guccione.lean`,
`Englib/Cert/Biomedical/GuccioneStress.lean`.
