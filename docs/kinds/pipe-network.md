# Pipe network certificates

| `kind` | Claim |
|---|---|
| `"pipe-network"` | a water network state satisfies continuity exactly and energy within a tolerance |

A `pipe-network` certificate claims a steady state of a water distribution
network. Schema: [`schemas/pipe-network.schema.json`](../../schemas/pipe-network.schema.json);
authoritative definitions: `Englib/Civil/Hydraulic/PipeNetwork.lean`,
`Englib/Cert/Civil/Hydraulic/PipeNetwork.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"pipe-network"` | required |
| `pipes` | list of `{u, v, resistance}` | pipe from node `u` to node `v` (flow orientation), head loss `r Q \|Q\|`, `r > 0` |
| `reservoirs` | list of `{node, head}` | fixed-head nodes, at least one, distinct |
| `demands` | `n` rationals | water withdrawn at each node |
| `flows` | one rational per pipe | positive from `u` to `v` |
| `heads` | `n` rationals | hydraulic head at each node; `n` is the length of this list |
| `tolerance` | rational | bound on the energy residual of every pipe |
| `law` | `{name, version}` | optional: the head-loss law; default `quadratic` version 1 |

**Head-loss laws.** Each law gives the head lost as `r Q |Q|^e`:

| `law` | head loss | flow exponent |
|---|---|---|
| `quadratic` 1 (default) | `r Q \|Q\|` | 2 (Darcy–Weisbach with a fixed friction factor; Chezy–Manning) |
| `hazen-williams` 1 | `r Q \|Q\|^0.852` | 1.852 (Hazen–Williams) |

The flow exponents come from the US EPA *Draft EPANET 2.2 Users Manual* (August 2019),
section 3.1 "Pipes", Table 3.1. The resistance `r` comes from the pipe's length, diameter and
roughness, and is an input. An unknown name or version is refused, with the list of known laws.
A power such as `|Q|^0.852` is not a fraction, so the checker finds two fractions just below and
just above it, proves they are on each side with whole powers, and checks the head drop against
both.

Units must be coherent, e.g. heads in m, flows in m³/s, resistances in s²/m⁵
(Darcy–Weisbach: `r = 8 f L / (g π² D⁵)`).

**What is checked.** Continuity **exactly** at every junction (net outflow
through the pipes equals minus the demand), heads at reservoirs as given, and
`|H_u − H_v − h(Q)| ≤ tolerance` on every pipe, where `h` is the law's head loss. Looped networks have
irrational solutions in general, hence the tolerance; branched networks can
be certified with `tolerance = 0`.

**What it proves**, for the certified state, with any law:

* the reservoirs supply exactly the total demand (`Balanced.total_supply`);
* power balance, `Σ Q (H_u − H_v) = Σ H (supply − demand)` (Tellegen,
  `Balanced.power_balance`);
* on every pipe, the head drop is within the tolerance of the law's head loss
  (`VerifiedPipeNetwork.energy_within`, over the reals);
* so each pipe loses at least `Q h(Q) − tolerance · |Q|`, and `Q h(Q) ≥ 0`
  (`HeadLossLaw.flow_mul_drop_ge`, `HeadLossLaw.flow_mul_loss_nonneg`);
* the head drops along every pipe whose loss is more than the tolerance
  (`HeadLossLaw.drop_pos`).

**Large networks.** The balance at every node is computed in one pass over the pipes, with a
proof that it gives the same totals; 40,000 pipes take about 8 s (quadratic law) or 22 s
(Hazen–Williams).

It does not prove that the state is close to the exact solution of the
network equations (that needs a stability estimate of the equations), nor
anything about pressures, pumps, valves, minor losses or transients.
`examples/python/pipe_network.py` produces certificates: a Newton solve in
floating point, rational flows that satisfy continuity exactly on a spanning
forest of the reservoirs, and heads propagated exactly along it.

**Error messages**: shape errors as for other kinds;
`pipes[j].resistance must be > 0`, `pipes[j]: endpoints coincide`,
`reservoirs: at least one reservoir is needed`, `reservoirs[t]: node i repeated`,
`continuity fails at junction i: outflow …, demand …`,
`heads[i] differs from the head of reservoir i`,
`pipes[j]: the head drop is …, but the hazen-williams law (version 1) gives about … for the
flow …: off by about …, more than the tolerance …`, `law: "…" version … is not known; known
laws: …`.
