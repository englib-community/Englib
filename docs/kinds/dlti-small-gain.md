# Small-gain certificates

| `kind` | Claim |
|---|---|
| `"dlti-small-gain"` | two systems in a loop, each with a proved energy gain, `γ₁γ₂ < 1`: the loop cannot build up energy (robust stability against unmodelled dynamics) |

Two systems in a loop, each reading the other's outputs: a plant and its controller, or a
closed loop and the error its model leaves out (unmodelled dynamics, known only by a bound on
its gain). A `dlti-small-gain` certificate holds two `dlti-bounded-real` certificates, with
energy gains `γ₁`, `γ₂`; the checker checks both and that `γ₁²γ₂² < 1`. Then a signal that goes
round the loop comes back smaller, and the loop cannot build up energy. Schema:
[`schemas/dlti-small-gain.schema.json`](../../schemas/dlti-small-gain.schema.json); authoritative
definitions: `Englib/Control/SmallGain.lean`, `Englib/Cert/Control/SmallGain.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-small-gain"` | |
| `first` | `dlti-bounded-real` certificate | `m` inputs, `p` outputs |
| `second` | `dlti-bounded-real` certificate | `p` inputs, `m` outputs |

**What it proves.** For every pair of trajectories with `w₁ = z₂ + r₁`, `w₂ = z₁ + r₂`: without
outside inputs, `(1 − γ₁²γ₂²) Σ_{k<N} |z₁|² ≤ V₁(x₁₀) + γ₁² V₂(x₂₀)` over every horizon (from
rest, the outputs stay zero; `Cert.VerifiedSmallGain.free`); with outside inputs, for every
`ε > 0`, `(1 − q) Σ |z₁|² ≤ V₁ + γ₁²(1+ε) V₂ + γ₁²(1+1/ε) Σ |r₁|² + γ₁²γ₂²(1+ε)(1+1/ε) Σ |r₂|²`
with `q = γ₁²γ₂²(1+ε)²` (`Cert.VerifiedSmallGain.energy_le`): a finite energy gain when
`q < 1`.

**Producing one.** `small_gain_certificate(first, second)` (Python, standard library only),
with `(A, B, C, D)` of each system; each gain is proved by `bounded_real_certificate`. Example:
[`small_gain.py`](../../examples/python/small_gain.py).

**Limits.** Bounds on the outputs, not on states that no output sees. The theorems assume
trajectories that satisfy the loop; whether the loop has a solution when both systems have
direct feedthroughs is not checked. The bound on the neglected dynamics is an input.

**Error messages.** Those of `dlti-bounded-real`, after `first system:` or `second system:`;
`the systems do not close a loop: ...` (shapes); `the loop gain is not below one: γ₁²γ₂² = q
...`.
