# Solution verification: grid convergence index

| `kind` | Claim |
|---|---|
| `"grid-convergence"` | a claimed numerical uncertainty is at least Roache's grid convergence index, with the rule of Oberkampf and Roy (2010), Table 8.1 |

Solution verification estimates the discretization error of one result when the exact solution
is unknown. The same quantity is computed on two or three meshes refined by a constant factor
`r` (`f₁` fine, `f₃` coarse). With three meshes, `R = (f₃ − f₂) / (f₂ − f₁)` and the observed
order is `p̂ = ln R / ln r` (Oberkampf and Roy 2010, Eq. (8.70)). The grid convergence index is

`GCI = F_s / (r^p − 1) · |f₂ − f₁|` (Eq. (8.78)),

with the rule `"oberkampf-roy-2010-table-8.1"` (Section 8.6.2, Table 8.1): if
`|p̂ − p_f| / p_f ≤ 0.1` then `F_s = 1.25` and `p = p_f`, else `F_s = 3` and
`p = min (max (0.5, p̂), p_f)`. With two meshes, `F_s = 3` and `p = p_f`. The checker decides
every case with fractions (`r^p̂ = R` exactly; `√r` is squared out) and refuses oscillating
results (`R ≤ 0`), for which the observed order is undefined. The report gives the Richardson
estimate `f₁ + (f₁ − f₂) / (r^p − 1)` (Eq. (8.71)) when it is a fraction.

```json
{ "kind": "grid-convergence", "rule": "oberkampf-roy-2010-table-8.1",
  "refinementRatio": {"num": 2, "den": 1}, "formalOrder": 2,
  "solutions": [ {"num": 9706, "den": 10000}, {"num": 9724, "den": 10000},
                 {"num": 9796, "den": 10000} ],
  "uncertainty": {"num": 8, "den": 10000}, "quantity": "lift coefficient" }
```

**What it does not prove**: the GCI estimates an uncertainty (Roache aimed at about 95%
coverage); it is not a bound on the error, and far from the asymptotic range no factor of safety
is guaranteed to be conservative (Section 8.6.1). Systematic refinement (Section 5.4) and
round-off and iterative errors well below the discretization error (Section 8.3.3.5) are
evidence the checker does not have. Other rules (least squares, Eqs. (8.79)–(8.82); the factor of
safety of Xing and Stern, Eqs. (8.83)–(8.85)) would be other rule names.

Schema: [`schemas/grid-convergence.schema.json`](../../schemas/grid-convergence.schema.json);
authoritative definitions: `Englib/Core/Verification/GridConvergence.lean`,
`Englib/Cert/Core/Verification.lean`.
