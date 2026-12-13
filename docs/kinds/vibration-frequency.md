# Natural-frequency certificates

| `kind` | Claim |
|---|---|
| `"vibration-frequency"` | every natural frequency is at least a bound |

A `vibration-frequency` certificate claims that every natural circular
frequency `ω` of `M ẍ + K x = 0` satisfies `ω² ≥ λ`, i.e. every natural
frequency `f = ω / 2π ≥ √λ / 2π`. Schema:
[`schemas/vibration-frequency.schema.json`](../../schemas/vibration-frequency.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Linear.lean`,
`Englib/Cert/Mechanical/Vibration/Frequency.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"vibration-frequency"` | required |
| `M`, `K` | `n × n` rationals | mass and stiffness matrices (coherent units, e.g. kg and N/m) |
| `lambda` | rational `λ` | claimed lower bound on every `ω²` (rad²/s²) |
| `epsilon`, `L0`, `D0` | rational, `n × n`, `n` | `M − ε I = L0 · diag(D0) · L0ᵀ`, `ε > 0`, `D0 ≥ 0` (mass positive definite) |
| `L`, `D` | `n × n`, `n` | `K − λ M = L · diag(D) · Lᵀ`, `D ≥ 0` |

**What it proves**: `λ xᵀ M x ≤ xᵀ K x` for every `x` (Rayleigh bound), and
for every real mode `K φ = μ M φ`, `φ ≠ 0`: `λ ≤ μ = ω²`
(`VerifiedFrequency.le_of_mode`).

**Two-sided bound** (optional `trialVector` `φ`, `φᵀ M φ > 0`): the checker
computes `μ = R(φ) = φᵀ K φ / φᵀ M φ` exactly, and Lean proves that `λ` and every
other Rayleigh lower bound are at most `μ` (`VerifiedFrequency.bound_le_upper`).
By the classical Rayleigh–Ritz theorem (**not formalised** in Englib), the
smallest `ω²` is the greatest Rayleigh lower bound, hence
`ω₁² ∈ [λ, μ]` and `T₁ ∈ [2π/√μ, 2π/√λ]`. `frequency_certificate(M, K,
trial_iterations=4)` adds a trial vector from exact inverse iteration.

`examples/python/vibration.py` produces certificates: the largest `λ` with
`K − λ M` positive definite, found by bisection with exact `LDLᵀ`
factorisations, rounded down.

**Limits.** Linear model with exact matrices; the bound concerns the model,
not the built structure (mass and stiffness modelling errors are not
covered), and says nothing about response amplitudes or damping.

**Error messages**: shape errors; `epsilon must be > 0`, `D0[i] is negative`,
`D[i] is negative`, `M - epsilon·I ≠ L0·diag(D0)·L0ᵀ`,
`K - lambda·M ≠ L·diag(D)·Lᵀ`.
