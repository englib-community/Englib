# DC power flow certificates

| `kind` | Claim |
|---|---|
| `"dc-power-flow"` | a DC power flow solution with every line within its limit (optionally N−1 secure) |

A `dc-power-flow` certificate claims a DC power flow solution of a
transmission grid in which every line is within its thermal limit. Schema:
[`schemas/dc-power-flow.schema.json`](../../schemas/dc-power-flow.schema.json);
authoritative definitions: `Englib/Electrical/Power/DCPowerFlow.lean`,
`Englib/Cert/Electrical/Power/DCPowerFlow.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dc-power-flow"` | required |
| `lines` | list of `{u, v, susceptance, limit}` | line from bus `u` to bus `v`, susceptance `b > 0` and thermal limit (p.u.) |
| `slack` | bus index | reference bus, angle `0` |
| `injections` | `n` rationals | generation minus load at each bus (p.u.); the slack entry is ignored |
| `angles` | `n` rationals | bus voltage angles (rad); `n` is the length of this list |

**What is checked**, exactly: the slack angle is `0`; Kirchhoff's current
law at every other bus, with line flows `f = b (θ_u − θ_v)`; `|f| ≤ limit`
on every line. The DC model is linear, so exact rational solutions exist
and the certificate has no tolerance.

**What it proves**: the slack generator balances the other injections
(`Valid.slack_balance`), `Σ θ P = Σ f²/b ≥ 0` (`Valid.angle_power`), and
every line is within its limit (`VerifiedDCPowerFlow.within_limits`).

**N−1 security** (optional fields):

| Field | Type | Meaning |
|---|---|---|
| `emergencyLimits` | one rational per line | post-contingency limits (default: `limit`) |
| `contingencies` | one `{line, angles}` per line, each line exactly once | bus angles after the outage of `line` |

For every line `k`, the checker verifies that the angles are a valid power
flow with line `k` out of service (slack angle `0`, Kirchhoff's law with
line `k` carrying nothing) and that every other line is within its
emergency limit. Then the verdict is `n-1-secure` and
`VerifiedDCPowerFlow.n1Secure` proves `DCGrid.N1Secure`. An outage that
islands part of the grid has no valid post-contingency flow, so such a grid
cannot be certified. `dc_power_flow_certificate(grid, n1=True,
emergency_factor=...)` computes the states exactly or reports the first
failing outage.

**Generator outages** (optional fields):

| Field | Type | Meaning |
|---|---|---|
| `generators` | list of `{bus, output, participation, capacity}` | base output, participation factor `≥ 0` and capacity (p.u.) |
| `generatorContingencies` | one `{generator, angles}` per generator, each exactly once | bus angles after the outage of `generator` |

When generator `k` trips, each other generator `j` takes the share
`α_j / Σ_{l≠k} α_l` of its output (`DCGrid.redispatch`; the slack bus
absorbs the rest automatically). For every `k` the checker verifies a valid
power flow for the redispatched injections, every line within its emergency
limit, and every remaining generator within its capacity
(`DCGrid.GenSecure`); Lean also proves that the lost output is exactly
replaced (`sum_redispatch`). The base injections are taken as given: their
consistency with the generator outputs is the producer's responsibility.

**Limits.** The DC approximation itself: no losses, reactive power or voltage
magnitudes, no AC feasibility. N−1 covers single line outages with
unchanged injections and single generator outages with redispatch by
participation factors (no N−2, ramping limits, protection or dynamics).

**Error messages**: shape errors; `contingencies: expected one per line`,
`contingencies[t]: line k listed twice`,
`contingency of line k: the angles are not a valid post-contingency power flow`,
`contingency of line k: line j exceeds its emergency limit`;
`slack: bus i out of range`,
`lines[j].susceptance must be > 0`, `angles[i]: the slack angle must be 0`,
`Kirchhoff's current law fails at bus i: outflow …, injection …`,
`lines[j]: flow … exceeds the limit …`.

**Inputs refused**: `generatorContingencies` without a generator.
