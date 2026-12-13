# Sliding-mode control certificates

| `kind` | Claim |
|---|---|
| `"sliding-mode"` | a sliding-mode design reaches its boundary layer in time and keeps the tracking error bounded, for every model error within a bound |

Sliding-mode control (Slotine and Li, chapter 7) tracks a reference with a model known only up
to a bound. For a second-order plant tracked with the error `e`, the sliding variable is
`s = ė + λ e`; the command cancels the model's estimate and adds a switching term `c` with
`s c ≥ k |s|` outside a boundary layer `|s| ≤ φ` (a saturation `k sat(s/φ)`, against
chattering), so that `ṡ = d − c` with the model error `|d| ≤ F`. The checker checks the design
numbers; the theorems hold for **every** model error within the bound. Schema:
[`schemas/sliding-mode.schema.json`](../../schemas/sliding-mode.schema.json); authoritative
definitions: `Englib/Control/SlidingMode.lean`, `Englib/Cert/Control/SlidingMode.lean`.

| Field | Meaning | Condition |
|---|---|---|
| `F` | bound on the model error `|d|` | `≥ 0` |
| `eta` | reaching margin `η` | `> 0` |
| `k` | switching gain | `≥ F + η` |
| `phi` | boundary layer `φ` | `≥ 0` |
| `lambda` | surface slope `λ` | `> 0` |
| `s0`, `e0` | bounds on the initial `|s|` and `|e|` | `≥ 0` |
| `reach` | claimed time by which `|s| ≤ φ` | `≥ max(0, (s0 − φ)/η)` |
| `peak` | claimed bound on `|e(t)|`, `t ≥ 0` | `≥ max(e0, max(s0, φ)/λ)` |

All values are exact rationals.

**What it proves.** `Cert.VerifiedSlidingMode.reach_le`: `|s(t)| ≤ φ` for `t ≥ reach`;
`Cert.VerifiedSlidingMode.error_le`: `|e(t)| ≤ peak` for `t ≥ 0`. Underneath:
`|s(t)| ≤ max(|s(a)| − η (t − a), φ)` (`SlidingMode.abs_le_max`) and
`|e(t)| ≤ |e(a)| e^{−λ(t−a)} + (S/λ)(1 − e^{−λ(t−a)})` while `|s| ≤ S`
(`SlidingMode.abs_error_le`): after reaching, the error tends to within `φ/λ`.

**Producing one.** `sliding_mode_certificate(F, eta, phi, lam, s0, e0, k=None)` (Python,
standard library only) gives the tightest `reach` and `peak`. Example:
[`sliding_mode.py`](../../examples/python/sliding_mode.py).

**Limits.** `s` is assumed differentiable, which covers a continuous saturation (`φ > 0`); an
ideal switch (`φ = 0`) has solutions only in Filippov's sense, which the theorems do not model.
Continuous time: the sampling of a digital controller, measurement noise and the actuator's
limits are not modelled.

**Error messages.**

| Message | Cause |
|---|---|
| `the switching gain is too small to dominate the model error: k = ... but F + eta = ... is needed` | `k < F + η` |
| `the claimed reaching time is too short: ... guaranteed only after ..., not ...` | `reach` below `(s0 − φ)/η` |
| `the claimed peak error ... is too small: the guaranteed bound is ...` | `peak` below `max(e0, max(s0, φ)/λ)` |
| `eta (the reaching margin) must be > 0`, ... | a sign condition |
