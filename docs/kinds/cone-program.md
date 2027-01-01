# Bounds of cone programs (linear, second-order cone, semidefinite)

| `kind` | Claim |
|---|---|
| `"cone-program"` | a linear, second-order cone or semidefinite program: bounds on the optimum, or no feasible point |

A design found by a convex solver can be checked to be feasible; that **nothing cheaper exists**
needs the dual answer. The program is: minimise `cost · x` over the `x` with `rows · x = values`
in a product of cones.

```json
{"kind": "cone-program", "cones": [{"type": "psd", "size": 2}], "cost": [-2, -1, -1, -2],
 "rows": [{"coefficients": [[0, 1], [3, 1]], "value": 1}],
 "dual": [-3], "lower": -3, "point": [0.5, 0.5, 0.5, 0.5], "upper": -3}
```

- `cones`: the factors in the order of the coordinates: `nonneg` (each coordinate at least 0),
  `soc` (the first coordinate at least the length of the others), `psd` (a `d × d` symmetric
  positive semidefinite matrix, `d * d` coordinates row by row, `d` at most 200).
- `dual` and `lower`: a dual point `y`, one number per equation. `cost − Aᵀy` must lie in the
  cones; then no feasible point costs less than `b · y`.
- `point` and `upper`: a primal point that satisfies the equations exactly and lies in the cones.
- `ray`: a `y` with `−Aᵀy` in the cones and `b · y > 0`: no point is feasible.

All numbers are exact. A matrix is shown positive semidefinite by fraction-free elimination on
integers; the time grows with the cube of its size and with the length of its numbers. An interior-point
solver stops near the boundary of the cones, so round its answer to fractions with a margin: solve
with slightly tighter cones, or move the dual point inwards.

Proved: `Cert.VerifiedCone.lower_sound` and `infeasible_sound` (weak duality; S. Boyd and
L. Vandenberghe, *Convex Optimization*, 2004). **Verdicts:** `optimum-bounded`, `infeasible`.

Schema: [`schemas/cone-program.schema.json`](../../schemas/cone-program.schema.json). Python:
`cone_program_certificate(cones, cost, rows, dual=..., point=..., ray=...)`.

**What it does not cover.** That the program is your design problem; exponential and power cones.
