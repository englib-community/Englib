# Code verification: a manufactured solution with its source term proved

| `kind` | Claim |
|---|---|
| `"manufactured-solution"` | the source term given to a code is the differential operator applied to the manufactured solution, `L u = f` at every point; optionally, the boundary data are those of `u`, and the code's errors against `u` show its formal order |

The method of manufactured solutions verifies a code without an analytic solution: choose a
function `u`, put it in the equation, and give the code the source term `f = L u` that results
(and boundary data taken from `u`). The code's error against `u` must then fall at the formal
order of its scheme (P. J. Roache, "Code verification by the method of manufactured solutions",
*J. Fluids Eng.* 124 (2002) 4-10, [doi 10.1115/1.1436090](https://doi.org/10.1115/1.1436090);
the public report of the same title, Sandia National Laboratories SAND2000-1444 (2000),
[doi 10.2172/759450](https://doi.org/10.2172/759450)). Exponents and orders of derivatives above
1000 are refused: the time of the check grows with them. The fragile step is the derivation of `f`: with a sign error
there, the code solves another problem and a correct code looks wrong.

The certificate holds a linear differential operator `L = Σ a_k(x) D^{α_k}` whose coefficients
are polynomials, a polynomial solution `u` and the source `f`, all with exact fractions, in any
number of variables (time is one of them). The checker differentiates `u` itself, applies the
operator and compares `L u` with `f` coefficient by coefficient. It does not use the producer's
derivation at all.

```json
{ "kind": "manufactured-solution", "variables": ["x", "t"],
  "operator": [ { "coefficient": [ { "c": 1, "e": [] } ], "derivative": [0, 1] },
                { "coefficient": [ { "c": -0.5, "e": [] } ], "derivative": [2, 0] } ],
  "solution": [ { "c": 1, "e": [3] }, { "c": 1, "e": [1, 2] } ],
  "source": [ { "c": -3, "e": [1] }, { "c": 2, "e": [1, 1] } ],
  "box": { "lower": [0, 0], "upper": [1, 1] },
  "boundary": [ { "axis": 0, "side": "lower", "condition": "dirichlet", "value": [] },
                { "axis": 1, "side": "lower", "condition": "dirichlet",
                  "value": [ { "c": 1, "e": [3] } ] } ],
  "convergence": [ { "formalOrder": 2, "tolerance": 0.1,
                     "levels": [ { "spacing": 0.125, "error": 0.0041 },
                                 { "spacing": 0.0625, "error": 0.00103 } ],
                     "quantity": "largest nodal error at t = 1" } ] }
```

This is the heat equation `u_t − u_xx / 2 = f` with `u = x³ + x t²`: the operator has the terms
`1 · ∂/∂t` and `−1/2 · ∂²/∂x²`. A polynomial is a list of terms, the coefficient `c` times the
monomial with exponents `e` (variable 0 first, missing exponents are 0); a `derivative` lists
the orders of derivation in the same way.

Optional parts:

* `box` and `boundary`: conditions on faces of a box. The face is the end `"lower"` or
  `"upper"` of the variable `axis`; the `condition` is `"dirichlet"` (`u = value`),
  `"neumann"` (`∂u/∂n = value`, along the outward normal: `−∂u/∂x` on a lower face) or
  `"robin"` (`alpha · u + beta · ∂u/∂n = value`). Each is checked as an identity of polynomials
  on the plane of the face, so it holds at every point of the face. An initial condition is a
  Dirichlet condition on the lower face of the time variable.
* `convergence`: mesh studies of the code against `u`, each with the fields of an
  [`order-of-accuracy`](order-of-accuracy.md) certificate (without `kind`) and checked by the
  same function: on the two finest meshes the observed order is within `tolerance` of
  `formalOrder`.

The report also says which operator terms vanish on `u` (a solution that is linear in `x` does
not exercise a second derivative), and asks for a mesh study when there is none.

**What it does not prove**: that the code was run with this source and these boundary data,
that the errors are its errors against `u` (the checker trusts the values), or that the meshes
are in the asymptotic range. Nor that the conditions listed cover the whole boundary or make a
well-posed problem: each one is proved on its own face, a face without a condition is not
reported, and a `value` is compared with `u` on its face only. A polynomial that the scheme reproduces exactly gives a zero error
and no order: choose a degree above the order of the scheme. Operators that are not linear and
solutions that are not polynomials are not covered. A passed check is evidence for the absence
of the coding mistakes that the order would reveal, not of all mistakes.

Python: `englib_cert.manufactured` computes `f` from `u` (`manufactured_source`), the data of a
face (`manufactured_boundary`) and the certificate (`manufactured_solution_certificate`);
example `examples/python/manufactured_solution.py`.

Schema: [`schemas/manufactured-solution.schema.json`](../../schemas/manufactured-solution.schema.json);
authoritative definitions: `Englib/Core/Verification/Manufactured.lean`,
`Englib/Cert/Core/Verification/Manufactured.lean`.
