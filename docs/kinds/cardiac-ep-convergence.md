# Cardiac electrophysiology: convergence on the FDA test problems

| `kind` | Claim |
|---|---|
| `"cardiac-ep-convergence"` | a cardiac electrophysiology solver converges to the exact solution of an FDA test problem at its formal order |

The U.S. Food and Drug Administration publishes test problems with exact solutions for software
that solves the monodomain and bidomain equations of cardiac electrophysiology (FDA/CDRH,
*Verification Test Problems Cardiac Electrophysiology Modeling Software, Instructions For Use*,
16 March 2023, a regulatory science tool; after Pathmanathan and Gray, Int. J. Numer. Method.
Biomed. Eng. 30 (2014) 525–544). On `[0, 1]ᵈ` the exact transmembrane voltage is
`V(t, x) = √(1 + t) ∏ cos(j π x_j)`, with modes `j = 1, 2, 3`.

Englib **proves** that the published solution satisfies the equations
(`Englib.Biomedical.CardiacTestProblems`): the monodomain equation (1), the cell model (2),
(11)–(12), the zero-flux boundary condition (3), the initial conditions, and the bidomain
equations (4)–(5), in any dimension and for any `χ`, `C_m` and modes, when
`β = −Σ s_j k_j²` (so `−1.1`, `−5.9`, `−8.6` for the FDA problems, also proved).

The certificate gives `V` computed by the solver at a time `T` (Pathmanathan and Gray, Int. J.
Numer. Meth. Biomed. Engng. 30 (2014) 525–544, the original paper of these problems, use
`T = 1`; the FDA document fixes none) on structured grids, coarse to
fine (`axes`: the coordinates along each direction; `V`: the values at the nodes, the last
direction varying fastest). The checker computes the exact `V` at every node with proved
rational bounds of `cos` and `√`, bounds the largest nodal error of each grid, and checks that on
the two finest grids the observed order (Oberkampf and Roy 2010, Eq. (5.22)) is within
`tolerance` of `formalOrder`, for every error compatible with the bounds.

```json
{ "kind": "cardiac-ep-convergence", "problem": "monodomain-1d",
  "time": {"num": 1, "den": 1}, "formalOrder": {"num": 2, "den": 1},
  "tolerance": {"num": 1, "den": 10},
  "levels": [ { "spacing": {"num": 1, "den": 8}, "axes": [[{"num": 0, "den": 1}, ...]],
                "V": [ ... ] }, ... ] }
```

**What it does not prove**: the values are those of the solver (the checker trusts them); only
`V` at the nodes is compared, not `u` or the extracellular potential; the refinement parameter
must be refined together in space and time as the solver's formal order assumes; the
bidomain-with-bath problems have their own kind,
[`cardiac-bath-convergence`](cardiac-bath-convergence.md). The cell model is not physiological: a passed check
verifies the implementation of the equations, not a model of any heart, and says nothing about
patients or devices. At least four grids in the asymptotic range are recommended (Oberkampf and
Roy 2010, Section 5.5.1).

Schema: [`schemas/cardiac-ep-convergence.schema.json`](../../schemas/cardiac-ep-convergence.schema.json);
authoritative definitions: `Englib/Biomedical/CardiacTestProblems.lean`,
`Englib/Cert/Biomedical/CardiacEpConvergence.lean`.
