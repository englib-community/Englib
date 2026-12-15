# Code verification: observed order of accuracy

| `kind` | Claim |
|---|---|
| `"order-of-accuracy"` | on the two finest meshes, the observed order of accuracy is within a tolerance of the formal order |

Code verification compares a code with an exact solution of its mathematical model (an analytic
solution, or a manufactured one) on systematically refined meshes. The certificate lists the
meshes from coarse to fine, each with its spacing and its error (a norm of the difference with
the exact solution). The checker takes the two finest meshes, `r = h_c / h_f`, and checks

`p_f − tol ≤ ln (e_c / e_f) / ln r ≤ p_f + tol`

(Oberkampf and Roy, *Verification and Validation in Scientific Computing*, Cambridge University
Press, 2010, Section 5.3.2, Eqs. (5.22) and (5.23)) with fractions only:
`r ^ m ≤ (e_c / e_f) ^ q` for the bound `m / q`. The tolerance is the user's: the book does not
fix one.

```json
{ "kind": "order-of-accuracy", "formalOrder": {"num": 2, "den": 1},
  "tolerance": {"num": 1, "den": 10},
  "levels": [ { "spacing": {"num": 1, "den": 8}, "error": {"num": 41, "den": 10000} },
              { "spacing": {"num": 1, "den": 16}, "error": {"num": 103, "den": 100000} } ],
  "quantity": "L2 norm of the error in u" }
```

**What it does not prove**: that the errors are those of the code (the checker trusts the
values), that the exact solution is right, or that the meshes are in the asymptotic range; the
report asks for at least four meshes (Section 5.5.1, step 5) and for round-off and iterative
errors at most 1% of the discretization error (Section 5.3.2.2). A passed check is evidence for
the absence of the coding mistakes that the order would reveal, not of all mistakes.

Schema: [`schemas/order-of-accuracy.schema.json`](../../schemas/order-of-accuracy.schema.json);
authoritative definitions: `Englib/Core/Verification/Order.lean`,
`Englib/Cert/Core/Verification.lean`.
