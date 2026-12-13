# Sum-of-squares certificates for polynomial maps in discrete time

| `kind` | Claim |
|---|---|
| `"dt-sos-lyapunov"` | a polynomial map `x[k+1] = f(x[k])` is stable, globally or in a region |

For `x[k+1] = f(x[k])` with `f` polynomial: fields `f`, `V`, `epsilon`, `rho` (`0 ≤ ρ ≤ 1`),
`level`, and three Gram forms (`z1`… `D3`) with

* `V − ε|x|² = z1ᵀ Q1 z1`,
* `ρV − V∘f − s·(c − V) = z2ᵀ Q2 z2`, `s = z3ᵀ Q3 z3`.

With `z3` empty there is no multiplier, the level plays no part and the claim is **global**.
`V∘f` is computed exactly by substitution, so its degree is `deg V × deg f`. Schema:
[`schemas/dt-sos-lyapunov.schema.json`](../../schemas/dt-sos-lyapunov.schema.json); definitions:
`Englib/Core/Dynamics/Lyapunov/SOSDiscrete.lean`, `Englib/Cert/Core/Dynamics/Lyapunov/SOSDiscrete.lean`.
The checker proves `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε` for every motion (global) or every motion with
`V(x[0]) ≤ c` (`Cert.VerifiedDTSOS.sq_le`, `.tendsto_zero` when `ρ < 1`). Verdicts:
`exponentially-stable`, `bounded`, or the same with `-in-region`.

Python: `dt_sos_lyapunov_certificate(f, degree=2, region=False)`; with `region=True`, `V`
solves `AᵀPA − P = −I`. The pure-Python search is practical for one or two states and low
degrees (a two-state sampled system with a cubic term takes minutes): beyond that, compute
the Gram matrices with an SDP solver.
