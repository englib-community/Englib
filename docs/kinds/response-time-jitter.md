# Response-time certificates

| `kind` | Claim |
|---|---|
| `"response-time-jitter"` | a control loop is stable for every sequence of response times of its task up to a bound, the delay changing at every step |

A timing analysis of a controller's code gives a bound `R` on its response time: from the
instant the task samples the state to the moment its command is ready. A
`response-time-jitter` certificate claims that the loop `x[t+1] = A x[t] + B u[t]`, with
`u = K x` computed from an earlier sample, is exponentially stable for **every** sequence of
response times in `(0, R]`, when the actuator applies the latest command ready at each sampling
instant (period `h`).

The checker computes the largest delay `D = ⌈R / h⌉` samples. Lean proves that, at every step
from `D` on, the command applied was computed `1` to `D` samples earlier, even when response
times vary and commands overtake each other. The checker builds the `D` loops
(`StateSpace.jitterLoop`: the state is `x` followed by the last `D` commands) and checks one
Lyapunov certificate common to all of them, as for `dlti-switched-lyapunov`. A refusal names the
delay whose loop the certificate does not cover, or the number of delays that `R` needs.

**Inputs refused**: a system with no state.

Schema: [`schemas/response-time-jitter.schema.json`](../../schemas/response-time-jitter.schema.json);
authoritative definitions: `Englib/Control/ResponseTime.lean`, `Englib/Control/Delay.lean`,
`Englib/Cert/Control/ResponseTime.lean`.

| Field | Type | Meaning |
|---|---|---|
| `A`, `B`, `K` | `n × n`, `n × m`, `m × n` rationals | the plant and the state feedback `u = K x` |
| `period`, `maxResponseTime` | rationals | `h > 0` and the bound `R > 0` (same unit) |
| `P`, `epsilon`, `rho`, `L1`, `D1` | as for `dlti-switched-lyapunov` | the common certificate, of size `n + D·m` |
| `modes` | `D` × `{L2, D2}` | `ρP − M_dᵀPM_d = L2·diag(D2)·L2ᵀ` for a delay of `d + 1` samples |

What is still needed as evidence: the plant model, that every response time of the task is
within `R` (a worst-case analysis of the code on its processor, not measurements), and that the
actuator applies the latest command ready at each sampling instant. The first `D` steps, before
the first command arrives, are not covered.
