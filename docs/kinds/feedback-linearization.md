# Feedback linearization certificates

| `kind` | Claim |
|---|---|
| `"feedback-linearization"` | a feedback makes a polynomial system exactly linear in new coordinates (`ż = A z + B v`); with a gain and a Lyapunov certificate, the coordinates decay |

For a polynomial system `ẋ = f(x) + g(x) u`, a feedback `u = α(x) + β(x) v` can cancel the
nonlinearity: in new coordinates `z = T(x)` the system becomes exactly linear,
`ż = A z + B v` (Slotine and Li, chapter 6). The checker proves the identity
`∇T_l(x) · (f(x) + g(x)(α(x) + β(x) v)) = (A T(x) + B v)_l` as polynomials in `x` and `v`.
With an optional gain `v = K z` and a Lyapunov certificate of `A + B K`, it also proves
that `z(t) = T(x(t))` decays exponentially along every motion of the nonlinear system. Schema:
[`schemas/feedback-linearization.schema.json`](../../schemas/feedback-linearization.schema.json);
authoritative definitions: `Englib/Control/FeedbackLinearization.lean`,
`Englib/Cert/Control/FeedbackLinearization.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"feedback-linearization"` | |
| `f` | `n` polynomials | the drift |
| `g` | `n × m` polynomials | the input fields |
| `alpha`, `beta` | `m`, `m × m` polynomials | the feedback `u = α(x) + β(x) v` |
| `T` | `r` polynomials | the new coordinates |
| `A`, `B` | `r × r`, `r × m` rationals | the claimed linear dynamics of `z` |
| `K` | `m × r` rationals, optional | the gain `v = K z` |
| `closedLoop` | object, optional | a Lyapunov certificate of `A + B K` (with `K`): the fields of `ctlti-lyapunov` (`P`, `epsilon`, `alpha`, `L1`, `D1`, `L2`, `D2`) without `kind` and `A`, which the checker computes |

Polynomials are lists of terms `{"c": rational, "e": [exponents]}` as in `sos-lyapunov`; only the
`n` state variables may appear in `f`, `g`, `alpha`, `beta` and `T` (in the identity, the
variables `x_n, …, x_{n+m−1}` stand for the new inputs).

**What it proves.** `Cert.VerifiedFeedbackLin.hasDerivAt`: along every motion under
`u = α(x) + β(x) v(t)`, `d/dt T(x(t)) = A T(x(t)) + B v(t)`; `Cert.VerifiedFeedbackLin.decay`:
with `v = K T(x)`, `V(z(t)) ≤ e^{−2α(t−s)} V(z(s))` for the Lyapunov function `V` of the closed
loop.

**Producing one.** `feedback_linearization_certificate(f, g, alpha, beta, T, A, B, K=None)`
(Python, standard library only; polynomials as dicts `{exponents: coefficient}`); with `K`, the
Lyapunov certificate of `A + B K` comes from `ct_lyapunov_certificate`. Example:
[`feedback_linearization.py`](../../examples/python/feedback_linearization.py).

**Limits.** Polynomial models only. The identity holds for all `x`, but the commands it asks for
may exceed the actuator's limits far from the origin; the theorems are about `z = T(x)`, and that
`T` determines `x` is a separate claim.

**Error messages.**

| Message | Cause |
|---|---|
| `f: expected n polynomials ...` (and `g`, `alpha`, `beta`, `T`) | shapes |
| `T[l] uses x_k, but only the n state variables ... may appear in it` | a polynomial uses the new inputs or a missing state |
| `coordinate z_l = T_l(x) does not move linearly: ... the coefficient of x0^2·x1 is a in ∇T_l·(f + g u) but b in (A z + B v)_l` | the identity fails; the first differing monomial |
| `K is given without closedLoop` / `closedLoop is given without the gain K` | both or neither |
| `closedLoop: with this gain K, ... the Lyapunov certificate is not one of the loop A + B K` | the gain was changed, or the certificate is of another loop |
| `closedLoop: P - epsilon·I ≠ ...`, `closedLoop.D1[i] is negative`, ... | the Lyapunov witness is wrong |
