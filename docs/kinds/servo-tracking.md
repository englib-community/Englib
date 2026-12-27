# Position control (servo) certificates

| `kind` | Claim |
|---|---|
| `"servo-tracking"` | a servo's following error and command correction stay within their limits at every step, for every planned motion of the model, under bounded loads and feedforward errors |

A `servo-tracking` certificate bounds how far a servo lags its planned motion. The axis is
`x[k+1] = A x + B u + E d` (`d`: a load); the planned motion `r` is a motion of the model with
the command that produces it, `r[k+1] = A r + B u_ff`; the controller sends
`u = u_ff + δ + F (x − r)`, where `δ` is the error of the feedforward. Whatever the planned
motion, the error `e = x − r` follows `e[k+1] = (A + BF) e + [B E] (δ, d)`, so the certificate
is an invariant ellipsoid of this error system (the fields of `dlti-invariant-ellipsoid`): every
limit on the error (the following error of a coordinate, the correction `F e` of a command)
holds at every step **for every planned motion of the model**, every feedforward error and load
with `|δ|² + |d|² ≤ μ` at each step, and an error that starts in the ellipsoid (for example at
zero). Schema: [`schemas/servo-tracking.schema.json`](../../schemas/servo-tracking.schema.json);
authoritative definitions: `Englib/Control/Servo.lean`, `Englib/Cert/Control/Servo.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"servo-tracking"` | |
| `A`, `B`, `E` | `n × n`, `n × m`, `n × q` rationals | the axis, its commands and its loads |
| `F` | `m × n` rationals | the gain on the error |
| `P`, `lambda`, `kappa`, `mu`, `limits` | as `dlti-invariant-ellipsoid` | for the error system |
| `LM`, `DM` | `(n+m+q) × (n+m+q)`, `n+m+q` | the invariance matrix factorised: states, then commands, then loads |

**What it proves.** `servo_error_eq`: the error is the trajectory of the error system;
`Cert.VerifiedServo.limit_le`: `(h_j · (x[k] − r[k]))² ≤ b_j²` for every limit `j` and step `k`.

**Producing one.** `servo_certificate(A, B, E, F, mu, limits)` (Python, standard library only)
builds the error system and its invariant ellipsoid; `following_bound(A, B, E, F, mu, state)`
finds by bisection the smallest following error this construction proves. Example:
[`servo_tracking.py`](../../examples/python/servo_tracking.py).

**Limits.** A linear model of the axis; no saturation of the motor (put a limit on the
correction and keep the feedforward below the motor's limit minus it). A planned motion that
the model cannot follow exactly adds its mismatch to `δ`. The bound covers the worst sequence
of loads, so typical errors are much smaller.

**Error messages.** Those of `dlti-invariant-ellipsoid`, after `the error system
e⁺ = (A + BF) e + [B E] (δ, d) is not proved to stay in the ellipsoid:`; and the shapes of `A`,
`B`, `E`, `F`.

**Inputs refused**: a system with no state; a negative `mu` (no disturbance has such a size).
