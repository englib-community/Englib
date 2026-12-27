# Forced-vibration certificates

| `kind` | Claim |
|---|---|
| `"forced-vibration"` | the steady-state response to a harmonic load stays within amplitude limits |

A `forced-vibration` certificate claims the steady-state response of
`M ẍ + C ẋ + K x = F cos(Ω t)` and a bound on every displacement amplitude.
**Inputs refused**: a model with no unknown.

Schema: [`schemas/forced-vibration.schema.json`](../../schemas/forced-vibration.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Forced.lean`,
`Englib/Cert/Mechanical/Vibration/Forced.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"forced-vibration"` | required |
| `M`, `C`, `K` | `n × n` rationals | mass, damping and stiffness matrices |
| `F` | `n` rationals | load amplitude |
| `omega` | rational `Ω` | excitation circular frequency (rad/s) |
| `a`, `b` | `n` rationals | response `x(t) = a cos(Ω t) + b sin(Ω t)` |
| `amplitudeLimits` | `n` rationals `A ≥ 0` | required bound on each displacement |

**What is checked**, exactly: `(K − Ω² M) a + Ω C b = F`,
`(K − Ω² M) b − Ω C a = 0`, and `a_i² + b_i² ≤ A_i²` for every `i`. The
steady-state equations are linear, so for rational data the response is
rational and the check has no tolerance.

**What it proves**, over `ℝ`: `x` solves the equation of motion at every
time (`VerifiedForced.isForcedSolution`) and `|x_i(t)| ≤ A_i` for all `t`
(`VerifiedForced.abs_le`). Any other solution differs from `x` by a free
vibration, whose energy never increases with dissipative damping
(`IsForcedSolution.sub`, `energy_antitone`).

`examples/python/forced_vibration.py` produces certificates
(`forced_vibration_certificate` solves the `2n × 2n` system exactly).

**Limits.** One harmonic load and its steady state; linear viscous damping;
the model, not the built structure. Transients are covered only through the
energy argument above.

**Error messages**: shape errors;
`(K - Ω²M)·a + Ω·C·b ≠ F: a, b are not the steady-state response`,
`(K - Ω²M)·b - Ω·C·a ≠ 0: …`, `degree of freedom i: amplitude exceeds amplitudeLimits[i]`.
