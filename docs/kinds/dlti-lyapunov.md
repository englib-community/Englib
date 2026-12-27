# Discrete-time Lyapunov certificates

| `kind` | Claim |
|---|---|
| `"dlti-lyapunov"` | `x[k+1] = A x[k]` is exponentially stable |

A Lyapunov certificate claims that the discrete-time linear system
`x[k+1] = A x[k]` is exponentially stable. Schema:
[`schemas/dlti-lyapunov.schema.json`](../../schemas/dlti-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Discrete.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`.

### Fields

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-lyapunov"` | required |
| `A` | `n × n` rationals | system matrix (for a controller: the closed loop, e.g. `A − B K`) |
| `P` | `n × n` rationals | Lyapunov matrix, `V(x) = xᵀ P x` |
| `epsilon` | rational `ε` | must be `> 0` |
| `rho` | rational `ρ` | contraction rate, `0 ≤ ρ < 1` |
| `L1`, `D1` | `n × n`, `n` | `P − ε I = L1 · diag(D1) · L1ᵀ`, `D1 ≥ 0` |
| `L2`, `D2` | `n × n`, `n` | `ρ P − Aᵀ P A = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |
| `disturbance` | optional object | `{"bound": [δ₁, …, δₙ], "eta": η}`: disturbances `|w[k]ᵢ| ≤ δᵢ`, with `δᵢ ≥ 0`, `η > 0` and `(1 + η) ρ < 1` |

All identities are checked **exactly**. `P` need not be symmetric and `L1`,
`L2` need not be triangular: any factorisation with a nonnegative diagonal
proves semidefiniteness.

### What it proves

For every initial state `x₀`, with `x_k = Aᵏ x₀` and `V(x) = xᵀ P x`:

* `V(x_k) ≤ ρᵏ V(x₀)` (`LyapunovCert.Valid.decay`);
* `(x_k)ᵢ² ≤ ρᵏ V(x₀) / ε` for every component `i` (`Valid.sq_le`);
* a tighter bound for each state, `(x_k)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x₀)`
  (`Valid.sq_le_inv`). The checker computes `P⁻¹` itself and checks
  `P · P⁻¹ = 1` exactly, so the certificate needs no extra field. `(P⁻¹)ᵢᵢ`
  is never more than `1/ε`, and can be much less for the states that `P`
  weighs heavily. `englib-check` reports these numbers as
  `stateBoundFactors`;
* every component tends to `0` (`Valid.tendsto_zero`).

With a `disturbance`, for every trajectory of `x[k+1] = A x[k] + w[k]` with
`|w[k]ᵢ| ≤ δᵢ`, and with `ρ' = (1 + η) ρ` and `γ = Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`:

* `x[k]ᵢ² ≤ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ')) / ε`
  (`Cert.VerifiedLyapunov.disturbed_sq_le`): exponential decay towards the
  **ultimate bound** `(1 + 1/η) γ / ((1 − ρ') ε)`, which `englib-check`
  reports as `ultimateBound` (an exact rational);
* for each state, the tighter
  `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ'))`
  (`Cert.VerifiedLyapunov.disturbed_sq_le_inv`), with ultimate bounds
  `(P⁻¹)ᵢᵢ (1 + 1/η) γ / (1 − ρ')`, reported as `ultimateBounds` (one exact
  rational per state; Python: `ultimate_bounds`).

For one state, `(P⁻¹)ᵢᵢ V` is the best bound that the value of `V` alone
can give: it is reached on the edge of the ellipsoid `V(x) ≤ V`. Still, the
bound is sufficient, not tight: an ellipsoid argument is usually
conservative by one or two orders of magnitude
(`examples/python/digital_controller.py` compares it with a simulation).
A controller with a one-sample computation delay is certified by passing
the augmented matrix `[[A, B K], [I, 0]]` as `A`
(`Control.Delay`). A delay of `d` samples is certified by passing
`inputDelayLoop A B K d` (Python: `input_delay_loop`), whose state is the
plant state and the last `d` commands.

`examples/python/lyapunov.py` produces certificates: it solves
`AᵀPA − P = −I` exactly (so `P ≽ I`), and uses `ε = 1/2`,
`ρ = 1 − 1/(2·trace P)` and exact `LDLᵀ` factorisations. You may supply your
own `P` (for example from a floating-point LMI solver, rationalised): the
checker arbitrates.

**Limits.** Exact linear model only: sampling, saturation, model
uncertainty and nonlinear effects are not covered. Quantisation and
rounding are covered only through a `disturbance` whose bounds you must
justify, and a delay only through a fixed number of samples (one, or `d`),
which assumes the command always arrives exactly that late: jitter and
overruns are not covered. See [DISCLAIMER.md](../../DISCLAIMER.md).

### Error messages

| Message | Cause |
|---|---|
| `A: expected n rows ...`, `D1: expected n entries ...` | shape (`n` is the number of rows of `A`) |
| `epsilon must be > 0` / `rho must satisfy 0 ≤ rho < 1` | scalars |
| `D1[i] is negative` | diagonal sign |
| `D2[i] is negative: rho·P - Aᵀ·P·A is not positive semidefinite, …` | `ρ` too small for this `P` (for instance the optimum of a floating-point LMI solver, claimed exactly) |
| `P - epsilon·I ≠ L1·diag(D1)·L1ᵀ` | first factorisation wrong |
| `rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ` | second factorisation wrong (e.g. certificate for another `A`) |
| `disturbance.bound[i] is negative`, `disturbance.eta must be > 0` | disturbance data |
| `disturbance: need (1 + eta)·rho < 1` | `η` too large for this `ρ` |

**Inputs refused**: a system with no state.
