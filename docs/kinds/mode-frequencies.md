# Mode-frequencies certificates

| `kind` | Claim |
|---|---|
| `"mode-frequencies"` | each natural frequency, by its number, lies in a given range; a computed mode shape matches the true one (MAC) |

A `mode-frequencies` certificate gives the stiffness matrix `K` (symmetric), the mass matrix `M`,
and `modes`: claims `{"mode": k, "lo": a, "hi": b}`, "frequency number `k` lies in `[a, b)` hertz"
(number 1 is the lowest; repeated frequencies count once each). Schema:
[`schemas/mode-frequencies.schema.json`](../../schemas/mode-frequencies.schema.json); definitions:
`Englib/Core/Modes/Count.lean`, `Englib/Core/Modes/Basis.lean`,
`Englib/Cert/Core/Modes/Frequencies.lean`.

**What it proves**: the structure has a full set of modes, and in every full set at most `k − 1`
frequencies are below `a` and at least `k` are below `b`. The checker never computes a frequency.
It factors `K − σ M = L D Lᵀ` with fractions just above `a` and just below `b`, and counts the
negative entries of `D`: that count is the number of frequencies below `σ` (Sylvester's law of
inertia, proved in Lean).

**Mode shapes.** A claim can also carry `"shape"` (a computed mode shape `v`, one number per
coordinate) and `"mac"` (a number up to 1). Then the checker also needs mode `k` to be the only
mode in the range: exactly `k − 1` below `a` and exactly `k` below `b`. It computes, with
fractions, `μ = vᵀKv / vᵀMv`, the leftover `r = K v − μ M v`, and `w` with `M w = r`. It proves
that in every full set of modes, the MAC between `v` and the one mode `φ` in the range is at
least `mac`. Here MAC = `(φᵀ M v)² / (vᵀ M v · φᵀ M φ)`: it weighs each point by its mass, and 1
means the same shape. The proof: write `v` as a sum of modes. The part made of other modes is at
most `wᵀ M w / γ²`, where `γ` is how far `μ` sits inside the range (`Core.Modes.Shape`).

**Inputs refused**: a structure with a mode that grows (`λ < 0`: it buckles, or a support is
missing) faster than 0.1 Hz, as `√−λ / 2π` (`VerifiedModeFrequencies.steady`). Such a mode has no
frequency, and would be counted as 0 Hz.
