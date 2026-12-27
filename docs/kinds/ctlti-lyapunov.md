# Continuous-time Lyapunov certificates

| `kind` | Claim |
|---|---|
| `"ctlti-lyapunov"` | `ẋ = A x` is exponentially stable |

A `ctlti-lyapunov` certificate claims that `ẋ = A x` is exponentially stable.
**Inputs refused**: a system with no state.

Schema: [`schemas/ctlti-lyapunov.schema.json`](../../schemas/ctlti-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Continuous.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`. The fields are those of
`dlti-lyapunov` with `alpha` instead of `rho`:

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"ctlti-lyapunov"` | required |
| `A` | `n × n` rationals | system matrix (for a controller: the closed loop) |
| `P`, `epsilon`, `L1`, `D1` | as above | `P − ε I = L1 · diag(D1) · L1ᵀ`, `D1 ≥ 0`, `ε > 0` |
| `alpha` | rational `α` | decay rate, `α > 0` |
| `L2`, `D2` | `n × n`, `n` | `−(Aᵀ P + P A) − 2α P = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |

**What it proves.** The certificate is checked over `ℚ` and transported to
`ℝ` (`CTLyapunovCert.Valid.map_rat`). For every real solution of `ẋ = A x`:

* `V(x(t)) ≤ e^{−2α(t−s)} V(x(s))` for `s ≤ t` (`Valid.decay`);
* `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0` (`Valid.sq_le`);
* for each state, the tighter `x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))`
  (`Valid.sq_le_inv`; `stateBoundFactors` in the output, as above);
* every component tends to `0` (`Valid.tendsto_zero`).

`examples/python/lyapunov_continuous.py` produces certificates: it solves
`AᵀP + PA = −I` exactly and uses `ε = 1/(2·trace P⁻¹)`,
`α = 1/(4·trace P)` and exact `LDLᵀ` factorisations. These choices always
work for a Hurwitz `A` but give a conservative `α`; you may supply your own
`P`, `ε`, `α`.

**Limits.** Exact linear model only: discretisation, saturation, delays,
the controller's implementation and model uncertainty are not covered.

**Error messages** are those of `dlti-lyapunov`, with
`alpha must be > 0` and `-(Aᵀ·P + P·A) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ`.
