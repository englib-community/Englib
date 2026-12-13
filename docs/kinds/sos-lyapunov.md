# Sum-of-squares certificates for polynomial systems

| `kind` | Claim |
|---|---|
| `"sos-lyapunov"` | a polynomial system `ẋ = f(x)` has a polynomial Lyapunov function: every state bounded, or decaying |

A `sos-lyapunov` certificate claims that the polynomial system `ẋ = f(x)` (each `fⱼ` a
polynomial with fraction coefficients) has a polynomial Lyapunov function `V`. Polynomials are
lists of terms `{"c": rational, "e": [e₀, e₁, …]}` for `c·x₀^e₀·x₁^e₁⋯`. Schema:
[`schemas/sos-lyapunov.schema.json`](../../schemas/sos-lyapunov.schema.json); definitions:
`Englib/Core/Poly/Multi.lean`, `Englib/Core/Dynamics/Lyapunov/SOS.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov/SOS.lean`.

| Field | Type | Meaning |
|---|---|---|
| `f` | `n` polynomials | the vector field, `ẋⱼ = f[j](x)` |
| `V` | polynomial | the Lyapunov function |
| `epsilon` | rational | `ε > 0` |
| `alpha` | rational | `α ≥ 0` |
| `z1`, `L1`, `D1` | monomials, `m₁ × m₁`, `m₁` | `V − ε|x|² = z1ᵀ Q1 z1` with `Q1 = L1·diag(D1)·L1ᵀ`, `D1 ≥ 0` |
| `z2`, `L2`, `D2` | monomials, `m₂ × m₂`, `m₂` | `−∇V·f − 2αV = z2ᵀ Q2 z2` with `Q2 = L2·diag(D2)·L2ᵀ`, `D2 ≥ 0` |

Both identities are checked coefficient by coefficient, exactly. The checker proves
`V(x(t)) ≤ e^{−2αt} V(x(0))` and `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for every motion defined for
all times (`Cert.VerifiedSOSLyapunov.sq_le`), and convergence to `0` when `α > 0`
(`Cert.VerifiedSOSLyapunov.tendsto_zero`); the verdict is `exponentially-stable` or, with
`α = 0`, `bounded`. Refusals name the first monomial whose coefficients differ, with both
values, or a negative `D1`/`D2`. The claims are global (for every state); a system that is
stable only near rest needs a local certificate, not yet available.

Python: `sos_lyapunov_certificate(f, degree=4, alpha=None)` with `f` a list of dicts
`{exponents: coefficient}`. It solves the coefficient identities exactly, removes the Gram
monomials that cannot carry a positive entry (Newton polytope, then the search itself), and
searches `P` and `Q2` with the pure-Python ellipsoid method; the rate `α` is then the largest
with `Q2 − 2αP ≽ 0`, exact. The search grows quickly with the number of states and the degree:
for larger systems, compute `V` and the Gram matrices with an SDP solver and write them in.
