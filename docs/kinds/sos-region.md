# Region-of-attraction certificates

| `kind` | Claim |
|---|---|
| `"sos-region"` | a polynomial system is stable inside a region `V(x) < c` (region of attraction) |

A system that is not stable from every state (a softening spring, a pendulum) may be stable
near rest. A `sos-region` certificate has the fields of `sos-lyapunov` plus a level `level`
(`c`) and a multiplier `s = z3ᵀ Q3 z3` (`z3`, `L3`, `D3`, `D3 ≥ 0`), with

* `V − ε|x|² = z1ᵀ Q1 z1`,
* `−∇V·f − 2αV − s·(c − V) = z2ᵀ Q2 z2` (S-procedure: `V̇ ≤ −2αV` wherever `V ≤ c`).

Schema: [`schemas/sos-region.schema.json`](../../schemas/sos-region.schema.json). The checker
proves that every motion with `V(x(0)) < c` stays in the region and obeys
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` (`Cert.VerifiedSOSRegion.sq_le`, `.tendsto_zero`); nothing is
claimed for other starts. Verdicts: `exponentially-stable-in-region`, `bounded-in-region`.

Python: `sos_region_certificate(f, alpha=None)`. `V = xᵀPx` solves `AᵀP + PA = −I` for the
linearisation `A` (exact), the largest level is found by doubling and bisection, and the
certificate uses `SOS_LEVEL_FRACTION` (9/10) of it so that the decay rate stays positive.
The region found is an estimate from inside: the true region of attraction may be larger.
