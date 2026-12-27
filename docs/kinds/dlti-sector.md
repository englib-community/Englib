# Sector nonlinearity certificates

| `kind` | Claim |
|---|---|
| `"dlti-sector"` | `x[k+1] = A x + B φ`, `y = C x`, is stable for every nonlinearity `φ` in the sectors (saturation, dead zone, uncertain gain) |
| `"ctlti-sector"` | the same in continuous time, `ẋ = A x + B φ(t)` |
| `"ctlti-popov"` | `ẋ = A x + B f(C x)` is stable for every fixed continuous `f` in the sectors `[0, k]` (Popov criterion) |

A `dlti-sector` certificate claims that the Lur'e system `x[k+1] = A x[k] + B φ[k]`,
`y = C x`, is exponentially stable **for every nonlinearity** whose channels stay in their
sectors: `(φᵢ − aᵢ yᵢ)(φᵢ − bᵢ yᵢ) ≤ 0`, so `φᵢ` lies between `aᵢ yᵢ` and `bᵢ yᵢ`. A
saturation or a dead zone is in `[0, 1]`; an actuator that gives between 50 % and 100 % of the
command is in `[1/2, 1]`. The nonlinearity may change with time. Schema:
[`schemas/dlti-sector.schema.json`](../../schemas/dlti-sector.schema.json); definitions:
`Englib/Control/Sector.lean`, `Englib/Cert/Control/Sector.lean`.

| Field | Type | Meaning |
|---|---|---|
| `A`, `B`, `C` | matrices | `n × n`, `n × m`, `m × n`: the linear part, `m` nonlinear channels |
| `a`, `b` | `m` rationals | lower and upper slopes of the sectors |
| `P` | `n × n` | the Lyapunov matrix, `V(x) = xᵀPx` |
| `epsilon`, `L1`, `D1` | | `P − εI = L1·diag(D1)·L1ᵀ`, `ε > 0`, `D1 ≥ 0` |
| `rho` | rational | `0 ≤ ρ < 1`: `V` shrinks by `ρ` per step |
| `tau` | `m` rationals | multipliers `τᵢ ≥ 0` (S-procedure) |
| `L2`, `D2` | `(n+m) × (n+m)`, `n+m` | the sector matrix `[[ρP − AᵀPA + Cᵀ diag(τab) C, −AᵀPB − Cᵀ diag(τ(a+b))/2], [·, diag(τ) − BᵀPB]] = L2·diag(D2)·L2ᵀ`, `D2 ≥ 0` (states first) |

The checker proves `V(x[k]) ≤ ρᵏ V(x[0])`, `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])` and convergence to
`0` for every motion whose nonlinearities stay in their sectors
(`Cert.VerifiedSector.sq_le_inv`, `Cert.VerifiedSector.tendsto_zero`). This is the
discrete-time circle criterion: it is sufficient, not necessary, so a missing certificate does
not prove instability. A sector that holds only for small `y` (for example around an
operating point) gives nothing here. For a loop `u = −sat(K x)` on `x[k+1] = A x + B_u u`,
take `B = −B_u` and `C = K`.

Python: `sector_certificate(A, B, C, sectors, P=None, tau=None)` searches `P` and `τ` by an
LMI in pure Python (the ellipsoid method with a bisection on `ρ`), rounds them to fractions
and chooses the smallest exact `ρ` that works for them. Refusals name the condition:
`tau[i]` negative, a negative `D2` (the sector matrix is not positive semidefinite: `ρ` too
small, a sector too wide, or another `P` or `τ`), a negative diagonal entry of the sector
matrix (named by state or channel: then no factorisation can exist), or a factorisation that
does not fit the system, the sectors or `P`.

**Continuous time (`ctlti-sector`).** The same claim for `ẋ = A x + B φ(t)`, `y = C x`:
the fields are those of `dlti-sector` with `alpha` (`α > 0`) instead of `rho`, and the sector
matrix `[[−(AᵀP + PA) − 2αP + Cᵀ diag(τab) C, −PB − Cᵀ diag(τ(a+b))/2], [·, diag(τ)]]`.
The checker proves `V̇ ≤ −2αV` for every nonlinearity in the sectors, hence
`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))` and convergence to `0` along every real motion whose
nonlinearities stay in their sectors at every time (`Cert.VerifiedCTSector.sq_le_inv`,
`Cert.VerifiedCTSector.tendsto_zero`; `Englib/Control/Sector/Continuous.lean`). Schema:
[`schemas/ctlti-sector.schema.json`](../../schemas/ctlti-sector.schema.json). Python:
`sector_certificate(..., continuous=True)` searches the largest `α` (doubling, then bisection)
and chooses the largest exact `α` that works for the rounded `P` and `τ`. A negative `D2` now
means `α` too large, a sector too wide, or another `P` or `τ`.

**Fixed nonlinearities: the Popov criterion (`ctlti-popov`).** When each nonlinearity is a
fixed, continuous function of its input, `φᵢ(t) = fᵢ(yᵢ(t))` with `0 ≤ fᵢ(s) s ≤ kᵢ s²`
(sector `[0, kᵢ]`), the Lur'e–Postnikov function `V(x) = xᵀPx + 2 Σᵢ ηᵢ ∫₀^{yᵢ} fᵢ` proves
more than the circle criterion: for instance a spring with an extra nonlinear stiffness,
which a stiffness changing with time could destabilise. Fields: `A`, `B`, `C`, `k` (the
slopes), `P`, `epsilon`, `L1`, `D1`, `alpha`, `eta` (`ηᵢ ≥ 0`), `tau` (`τᵢ ≥ 0`), and `L2`,
`D2` factoring the Popov matrix
`[[−(AᵀP + PA) − 2αQ, −PB − AᵀCᵀN − Cᵀ T_k/2], [·, T − NCB − BᵀCᵀN]]`, with `N = diag(η)`,
`T = diag(τ)`, `T_k = diag(τᵢkᵢ)` and `Q = P + Cᵀ diag(ηᵢkᵢ) C`. The checker proves
`V̇ ≤ −2αV`, hence `x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} x(0)ᵀQx(0)` and convergence to `0` for every
such `f` (`Cert.VerifiedPopov.sq_le_inv`, `Cert.VerifiedPopov.tendsto_zero`;
`Englib/Control/Sector/Popov.lean`). Nothing is claimed for a nonlinearity that changes
with time or has memory. Schema:
[`schemas/ctlti-popov.schema.json`](../../schemas/ctlti-popov.schema.json). Python:
`popov_certificate(A, B, C, slopes, P=None, eta=None, tau=None)`.

**Inputs refused**: a system with no state.
