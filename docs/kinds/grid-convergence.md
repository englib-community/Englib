# Solution verification: grid convergence index

| `kind` | Claim |
|---|---|
| `"grid-convergence"` | a claimed numerical uncertainty is at least the grid convergence index, with the rule `gci-v1` |

Solution verification estimates the discretization error of one result when the exact solution
is unknown. The same quantity is computed on two or three meshes refined by a constant factor
`r` (`f₁` fine, `f₃` coarse). With three meshes, `R = (f₃ − f₂) / (f₂ − f₁)` and the observed
order is `p̂ = ln R / ln r`. The grid convergence index is

`GCI = F_s / (r^p − 1) · |f₂ − f₁|`,

with the rule `"gci-v1"`: if `|p̂ − p_f| / p_f ≤ 0.1` then `F_s = 1.25` and `p = p_f`, else `F_s
= 3` and `p = min (max (0.5, p̂), p_f)`. With two meshes, `F_s = 3` and `p = p_f`. The factors
`1.25` and `3` and the agreement within 10 % follow C. J. Roy, AIAA paper 2010-126 (2010), Table
1 (a work of the U.S. Government); the lower bound `0.5` on the order follows Oberkampf and Roy,
*Verification and Validation in Scientific Computing* (2010), Table 8.1, restated in Lurie et
al., Front. Med. Eng. (2025), Section 2.4 (open access). The checker decides every case with
fractions (`r^p̂ = R` exactly; `√r` is squared out) and refuses oscillating results (`R ≤ 0`),
for which the observed order is undefined. The report gives the Richardson estimate `f₁ + (f₁ −
f₂) / (r^p − 1)` when it is a fraction.

```json
{ "kind": "grid-convergence", "rule": "gci-v1",
  "refinementRatio": 2, "formalOrder": 2,
  "solutions": [ 0.9706, 0.9724,
                 0.9796 ],
  "uncertainty": 0.0008, "quantity": "lift coefficient" }
```

**What it does not prove**: the GCI estimates an uncertainty (aimed at about 95% coverage); it
is not a bound on the error, and far from the asymptotic range no factor of safety is guaranteed
to be conservative. Systematic refinement and round-off and iterative errors well below the
discretization error are evidence the checker does not have. Other rules (a least-squares fit
over more meshes, or another factor of safety) would be other rule names.

Schema: [`schemas/grid-convergence.schema.json`](../../schemas/grid-convergence.schema.json);
authoritative definitions: `Englib/Core/Verification/GridConvergence.lean`,
`Englib/Cert/Core/Verification.lean`.
