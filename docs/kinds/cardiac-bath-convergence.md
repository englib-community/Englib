# Cardiac electrophysiology: convergence on the FDA bidomain-with-bath problems

| `kind` | Claim |
|---|---|
| `"cardiac-bath-convergence"` | a bidomain solver with a conductive bath converges to the exact solution of an FDA test problem at its formal order, for the voltage and the extracellular potential |

The U.S. Food and Drug Administration publishes test problems with exact solutions for software
that solves the bidomain equations with a conductive bath around the tissue (FDA/CDRH,
*Verification Test Problems Cardiac Electrophysiology Modeling Software, Instructions For Use*,
16 March 2023, Section 3.3, a regulatory science tool). Along `x₁` the tissue is `[0, 1]`, between
bath slabs `[−1, 0]` and `[1, 2]`; a stimulus current `α = 0.01` enters at `x₁ = 2` and leaves at
`x₁ = −1` (or a ground electrode holds `φ_e = 0` at `x₁ = −1`). With `κ = 1/√2`,
`σ_e = (1 − κ) σ_i / κ`, `σ_b = σ_e / 2`, `a = α / σ_e` and `b = α / σ_b = 2a`, the exact
solution is

* `V = √(1 + t) cos(π x₁) − a x₁` in the tissue;
* `φ_e = −κ √(1 + t) + b x₁ + C` on the left bath, `−κ √(1 + t) cos(π x₁) + a x₁ + C` in the
  tissue and `κ √(1 + t) + a + b (x₁ − 1) + C` on the right bath, with `C(t)` arbitrary
  (`κ √(1 + t) + b` with the ground electrode).

Englib **proves** that this solution satisfies the equations
(`Englib.Biomedical.CardiacTestProblems`, namespace `Bath`): the bidomain equations (4) and (5)
in the tissue, the cell model (6) with `u₃ = −a x₁`, the bath equation (9), the continuity of
`φ_e` and of the extracellular current across both interfaces, no intracellular current through
the tissue's faces (7), the stimulus (10) at both edges, the initial conditions and the ground
electrode variant. The equations hold for any `a`; the interface and edge conditions need
`a = α / σ_e` and `b = α / σ_b`, and `a = α π² (1 + √2) / 1.1` with the FDA constants is proved
too (`Cert.CardiacBath.aR_eq`).

The certificate gives `φ_e` at every node and `V` at the tissue nodes computed by the solver at a
time `T`, on structured grids coarse to fine (`axes`: the coordinates along each direction, the
first from `−1` to `2`, the others in `[0, 1]`; values with the last direction varying fastest).
The checker computes the exact `V` and `φ_e` at every node with proved rational bounds of `π`,
`√2`, `cos` and `√`, bounds the largest nodal error of each field on each grid, and checks that
on the two finest grids the observed order of each (Oberkampf and Roy 2010, Eq. (5.22)) is within
`tolerance` of `formalOrder`. Without the ground electrode (`"ground": false`), the value at the
first node, at `x₁ = −1`, is subtracted from every value of `φ_e` first: the arbitrary `C(t)`
cancels, and the result is compared with the grounded solution.

```json
{ "kind": "cardiac-bath-convergence", "problem": "bath-1d", "ground": true,
  "time": {"num": 1, "den": 1}, "formalOrder": {"num": 2, "den": 1},
  "tolerance": {"num": 1, "den": 5},
  "levels": [ { "spacing": {"num": 1, "den": 4}, "axes": [[{"num": -1, "den": 1}, ...]],
                "phiE": [ ... ], "V": [ ... ] }, ... ] }
```

**What it does not prove**: the values are those of the solver (the checker trusts them); only
`V` and `φ_e` at the nodes are compared, not `u`; the refinement parameter must be refined
together in space and time as the solver's formal order assumes. The FDA notes that these
problems are essentially one-dimensional in every dimension (the solution depends on `x₁` only).
The cell model is not physiological: a passed check verifies the implementation of the
equations, not a model of any heart, and says nothing about patients or devices. At least four
grids in the asymptotic range are recommended (Oberkampf and Roy 2010, Section 5.5.1).

**Example**: `examples/python/cardiac_bath_verification.py`, a finite-volume solver whose errors
fall by 4 at each refinement; the same solver with full control volumes at the ends of the
tissue instead of half ones is refused (observed order about 0.7).

Schema: [`schemas/cardiac-bath-convergence.schema.json`](../../schemas/cardiac-bath-convergence.schema.json);
authoritative definitions: `Englib/Biomedical/CardiacTestProblems.lean`,
`Englib/Cert/Biomedical/CardiacBathConvergence.lean`.
