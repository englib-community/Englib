# Vibration-decay certificates

| `kind` | Claim |
|---|---|
| `"vibration-decay"` | every free vibration decays at least like `e^{−αt}` |

A `vibration-decay` certificate claims that every free vibration of
`M ẍ + C ẋ + K x = 0` decays at least like `e^{−α t}`. Schema:
[`schemas/vibration-decay.schema.json`](../../schemas/vibration-decay.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Decay.lean`,
`Englib/Cert/Mechanical/Vibration/Decay.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"vibration-decay"` | required |
| `M`, `C`, `K`, `Minv` | `n × n` rationals | mass, damping, stiffness, and `M⁻¹` (checked: `Minv · M = I`) |
| `P`, `epsilon`, `alpha`, `L1`, `D1`, `L2`, `D2` | as for `ctlti-lyapunov`, size `2n` | Lyapunov certificate for `A = [[0, I], [−M⁻¹K, −M⁻¹C]]`, state `(x, ẋ)` with displacements first |

**What it proves** (`VerifiedDecay.sq_le`): for every real free vibration,
every displacement satisfies `x_i(t)² ≤ e^{−2αt} V(z(0)) / ε` for `t ≥ 0`
(velocities likewise, `decay_vel_sq_le`), and the structure comes to rest.

`examples/python/vibration_decay.py` produces certificates with the energy
weighting `Q = blockdiag(K, M)` and the largest certifiable `α`, within a
few percent of the true decay rate of the slowest mode.

**Error messages**: shape errors; `Minv · M ≠ I`, `epsilon must be > 0`,
`alpha must be > 0`, `P - epsilon·I ≠ L1·diag(D1)·L1ᵀ`,
`-(AᵀP + PA) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ for A = …`.

**Inputs refused**: a model with no unknown.
