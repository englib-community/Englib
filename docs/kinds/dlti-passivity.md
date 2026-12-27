# Passivity certificates

| `kind` | Claim |
|---|---|
| `"dlti-passivity"` | the system cannot create energy (passive, with excesses `ν`, `ρ`) |
| `"ctlti-passivity"` | the system cannot create energy (passive, with excesses `ν`, `ρ`) |

A passivity certificate claims that a system cannot create energy. Push on it with `w` (a
force, a current) and measure the matching `z` (the velocity at the same point, the voltage):
`w · z` is the power put in, and from rest the energy put in is never negative. Two passive
systems connected together stay passive, so a robot touching an unknown passive environment,
or two parts of a grid or a structure, can be proved stable part by part. The input excess
`ν` and the output excess `ρ` are margins of dissipation. Schemas:
[`schemas/dlti-passivity.schema.json`](../../schemas/dlti-passivity.schema.json),
[`schemas/ctlti-passivity.schema.json`](../../schemas/ctlti-passivity.schema.json);
authoritative definitions: `Englib/Control/Passivity.lean`,
`Englib/Control/Passivity/Continuous.lean`, `Englib/Cert/Control/Passivity.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-passivity"` or `"ctlti-passivity"` | `x[k+1] = A x + B w` or `ẋ = A x + B w` |
| `A`, `B`, `C`, `D` | `n × n`, `n × m`, `m × n`, `m × m` rationals | the system, `z = C x + D w`, with as many outputs as inputs |
| `P` | `n × n` rationals | storage matrix, `V(x) = xᵀ P x` (the stored energy) |
| `nu`, `rho` | rationals | the input and output excesses (`0` for plain passivity; negative values bound a shortage) |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LM`, `DM` | `(n + m) × (n + m)`, `n + m` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0` (states first, then inputs) |

where, with the supply rate `s(w, z) = 2 w · z − ν |w|² − ρ |z|²`,

- discrete: `M = [[P − AᵀPA − ρCᵀC, Cᵀ − AᵀPB − ρCᵀD], [·, D + Dᵀ − BᵀPB − νI − ρDᵀD]]`,
  so that `V(x[k+1]) ≤ V(x[k]) + s(w[k], z[k])`;
- continuous: `M = [[−(AᵀP + PA) − ρCᵀC, Cᵀ − PB − ρCᵀD], [·, D + Dᵀ − νI − ρDᵀD]]`, so
  that `V̇ ≤ s(w, z)`.

**What it proves.** From rest, `ν Σ |w[k]|² + ρ Σ |z[k]|² ≤ 2 Σ w[k] · z[k]` for every input
and horizon (`Cert.VerifiedPassivity.passive`) or, over `ℝ` and for every continuous input,
`ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z` (`Cert.VerifiedCTPassivity.passive`); with
`ν, ρ ≥ 0` the energy put in is never negative (`PassivityCert.Valid.energy_nonneg`,
`CTPassivityCert.Valid.energy_nonneg`). `englib-check` reports the verdict (`passive`,
`strictly-passive` or `passive-with-shortage`), `nu` and `rho`.

**Producing one.** `passivity_certificate(A, B, C, D, nu, rho)` and
`ct_passivity_certificate(A, B, C, D, nu, rho)` (Python, standard library only) solve a
Riccati equation for the passivity supply in floating point (through the Cayley transform in
continuous time), round `P` to fractions and factorise exactly. With `D = 0` in continuous
time `P B = Cᵀ` must hold exactly, and the rounded `P` is projected onto it. When the system
has no margin to spare (damping on a few states of a structure with several modes) the
floating-point search may not settle: pass `P=` yourself, for example the physical energy
(`diag(k, m)` for a spring `k` and a mass `m`).

**Limits.** Passivity for the stated linear model and storage `V`; it is not a proof of
stability by itself (a part of the state that `z` does not see may grow). A discrete-time
system needs a direct term: with `D = 0` only `ν ≤ 0` is possible. Passivity depends on
pairing each input with its own output: a sensor away from the actuator (non-collocated) is
usually not passive.

**Error messages.**

| Message | Cause |
|---|---|
| `C has r rows but B has m columns: ... as many outputs as inputs` | passivity pairs each input with one output |
| `A: expected n rows ...` (and `B`, `C`, `D`, `P`, `L0`, `LM`, ...) | shapes |
| `D0[i] is negative` / `DM[i] is negative` | diagonal sign |
| `P ≠ L0·diag(D0)·L0ᵀ` | `P` not certified positive semidefinite |
| `the passivity matrix has M[input j, input j] = v < 0: ... a pulse on input j takes out more energy than it puts in` | `ν` or `ρ` too large, or the system is not passive |
| `the passivity matrix has M[state i, state i] = v < 0: ... does not dissipate enough` | `P` is not a storage function with these excesses (`ρ` too large, another system) |
| `the passivity matrix of P, nu and rho ≠ LM·diag(DM)·LMᵀ` | passivity not proved for this system (wrong `P` or factorisation, a non-collocated output) |

**Inputs refused**: a system with no state.
