# Proofs of mixed-integer linear programs (VIPR)

| `kind` | Claim |
|---|---|
| `"vipr"` | a proof of a mixed-integer linear program: infeasible, or the optimum is within bounds |

A schedule, a cutting plan or a network design is often a mixed-integer program, and "no better
plan exists" or "no plan exists" cannot be seen from the plan. Exact solvers can write down their
reasoning in the VIPR format; the checker verifies every step with exact fractions.

A certificate holds the text of the file:

```json
{"kind": "vipr", "proof": "VER 1.0\nVAR 1\nx\nINT 1\n0\n..."}
```

The file lists the variables, which are integer, the objective, the constraints, the claim
(`RTP infeas` or `RTP range lb ub`), solutions, and derived constraints, each with its reason:
`asm` (a branch), `lin` (a combination), `rnd` (a combination, then rounding), `uns` (both sides
of a branch) and `sol` (a cut-off by a solution). The format is specified in the
[VIPR repository](https://github.com/ambros-gleixner/VIPR) and described in K. Cheung,
A. Gleixner and D. Steffy, *Verifying integer programming results*, IPCO 2017.

The checker proves that the claim is true of the program in the file
(`Cert.VerifiedVipr.sound`): the solutions are feasible, and the derivations show the bound, free
of assumptions. **Verdicts:** `optimum-bounded`, `infeasible`.

Version 1.1's incomplete steps (`lin weak`, `lin incomplete`) are refused; the completion tool of
the VIPR repository (`viprcomp`) turns them into complete ones.

Schema: [`schemas/vipr.schema.json`](../../schemas/vipr.schema.json). Python:
`vipr_certificate(path_or_text)`.

**What it does not cover.** That the program in the file is your model: compare its variables,
constraints and objective with yours.
