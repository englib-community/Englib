# Cardiac electrophysiology: the N-version benchmark of Niederer et al. (2011)

| `kind` | Claim |
|---|---|
| `"niederer-benchmark"` | a code ran the N-version benchmark with the set-up of Niederer et al. (2011), and the grid convergence index of its activation time at `P8` is at most the claimed uncertainty |

S. A. Niederer et al., "Verification of cardiac tissue electrophysiology simulators using an
N-version benchmark", *Phil. Trans. R. Soc. A* 369 (2011) 4331–4351, define one problem that
eleven codes solved: the monodomain equations with the ten Tusscher and Panfilov (2006)
epicardial cell model on a `20 × 7 × 3` mm slab, fibres along the long side, stimulated in a
`1.5` mm cube at one corner for `2` ms at `50 000` μA cm⁻³, with `χ = 140` mm⁻¹,
`C_m = 0.01` μF mm⁻², and the monodomain conductivities `σ = σ_i σ_e / (σ_e + σ_i)` from
`σ_i = 0.17, 0.019` and `σ_e = 0.62, 0.24` S m⁻¹ (Table 3). Results are compared through the
activation time (`0` mV upon first activation), notably at `P8`, the corner opposite the
stimulus, for the space steps `0.5`, `0.2`, `0.1` mm and the time steps `0.05`, `0.01`,
`0.005` ms. There is no exact solution.

Englib states the set-up and proves the monodomain conductivities, `527/3950 ≈ 0.1334` and
`114/6475 ≈ 0.01761` S m⁻¹, each below both of its parts, and that the line from `P1` to `P8`
is `√458 ≈ 21.4` mm long, the axis of the paper's Figure 2
(`Englib.Biomedical.NiedererBenchmark`).

The certificate gives the set-up the code used, in the units of Table 3, a relative
`setupTolerance`, and its runs `(dx, dt, p8)`. The checker refuses a set-up value off the
benchmark's and names the classic slips: an intracellular or extracellular conductivity in place
of the monodomain one, `χ` per cm or per μm, `C_m` per cm². Each run must use benchmark steps,
once. At the finest time step with runs at `0.2` and `0.1` mm, the grid convergence index of two
meshes (ratio `2`, factor of safety `3`, the formal order; Oberkampf and Roy 2010, Table 8.1)
must be at most the claimed `uncertainty` of the activation time at `P8` on the `0.1` mm mesh.
The report gives the spread over the time steps on `0.1` mm.

```json
{ "kind": "niederer-benchmark", "cellModel": "ten Tusscher and Panfilov 2006, epicardium",
  "setup": { "dimensions": [{"num": 20, "den": 1}, {"num": 7, "den": 1}, {"num": 3, "den": 1}],
             "stimulusEdge": {"num": 3, "den": 2}, "stimulusDuration": {"num": 2, "den": 1},
             "stimulusAmplitude": {"num": 50000, "den": 1}, "chi": {"num": 140, "den": 1},
             "capacitance": {"num": 1, "den": 100}, "sigmaLong": {"num": 527, "den": 3950},
             "sigmaTrans": {"num": 114, "den": 6475} },
  "setupTolerance": {"num": 1, "den": 1000000000},
  "runs": [ {"dx": {"num": 1, "den": 5}, "dt": {"num": 1, "den": 100}, "p8": {...}}, ... ],
  "formalOrder": 2, "uncertainty": {...} }
```

**What it does not prove**: that the code used the cell model it names, its initial state
(Table 2), the stimulus placement or the fibre direction (only the stated values are checked);
that the activation times are right (the benchmark has none to compare with: agreement with the
other codes is a separate comparison, for which see [`paired-comparison`](paired-comparison.md)
along a line or at points); that the GCI bounds the error (it estimates it, far from the
asymptotic range poorly). The positions of `P2`–`P9` are not stated: the paper gives none.

Schema: [`schemas/niederer-benchmark.schema.json`](../../schemas/niederer-benchmark.schema.json);
authoritative definitions: `Englib/Biomedical/NiedererBenchmark.lean`,
`Englib/Cert/Biomedical/NiedererBenchmark.lean`.
