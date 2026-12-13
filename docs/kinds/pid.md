# PID certificates

| `kind` | Claim |
|---|---|
| `"pid"` | a controller with three actions keeps a mass stable |

A certificate of kind `pid` gives
`massLow`, `massHigh`, `damping`, `stiffness`, `kp`, `ki`, `kd`.
Schema: [`schemas/pid.schema.json`](../../schemas/pid.schema.json); definitions:
`Englib/Control/PID.lean`, `Englib/Cert/Control/PID.lean`.

**What it proves**: a controller with three actions keeps a mass stable.
