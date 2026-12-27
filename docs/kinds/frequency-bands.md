# Frequency-bands certificates

| `kind` | Claim |
|---|---|
| `"frequency-bands"` | every natural frequency of a structure is above a limit and outside given bands |

A `frequency-bands` certificate gives the stiffness matrix `K` and the mass matrix `M` (consistent
units, for example N/m and kg), optionally a frequency `above` (hertz), and `bands` `[low, high]`
(hertz). Schema: [`schemas/frequency-bands.schema.json`](../../schemas/frequency-bands.schema.json);
definitions: `Englib/Core/Modes.lean`, `Englib/Cert/Core/Modes.lean`.

**What it proves**: every mode `K φ = λ M φ` (with `φ ≠ 0` and `λ ≥ 0`) has its frequency
`√λ / 2π` above `above` and in none of the bands. The checker never computes a frequency. For a
band `[a, b]` of `λ` values it builds `B = K Z K − (a + b) K + a b M`, with `Z` the exact inverse of
`M`. In every mode, `φᵀ B φ = (λ − a)(λ − b) φᵀ M φ`, so if `B` and `M` are positive definite (shown
by an exact `LDLᵀ` factorisation), no mode has `λ` in `[a, b]`. `π` is bounded by
`3.141592 < π < 3.141593`, and the bands are widened by these bounds. Damping is not included.

**Inputs refused**: neither `above` nor a band, so nothing to prove; without `above`, a structure
with a mode that grows (`λ < 0`: it buckles, or a support is missing) faster than 0.1 Hz, as `√−λ /
2π` (`VerifiedFrequencyBands.steady`). Such a mode has no frequency.
