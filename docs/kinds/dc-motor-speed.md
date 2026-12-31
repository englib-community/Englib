# DC motor speed certificates

| `kind` | Claim |
|---|---|
| `"dc-motor-speed"` | every steady state of a DC motor under a load torque turns at least at a speed, with a mechanical power at most `V²/(4R)` |

A `dc-motor-speed` certificate claims that a direct current motor turns at least at a speed under a
load torque (`Englib.Electrical.Machines.DCMotor`): from `V = R I + k ω` and `T = k I`, the speed is
`V / k − R T / k²`, and the mechanical power is at most `V² / (4 R)`. Units: V, ohm, V·s/rad (=
N·m/A), N·m, rad/s.

**What it does not prove**: brush drop, friction and armature reaction are not counted; the
resistance at the working temperature.

Schema: [`schemas/dc-motor-speed.schema.json`](../../schemas/dc-motor-speed.schema.json);
authoritative definitions: `Englib/Electrical/Machines/DCMotor.lean`,
`Englib/Cert/Electrical/DcMotorSpeed.lean`.

<!-- validity -->
**Range of validity** (`dc-motor-speed`). The numbers `constant`, `torque` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
