# Pipe network certificates

| `kind` | Claim |
|---|---|
| `"pipe-network"` | a water network state satisfies continuity exactly and energy within a tolerance; with elevations, the pressure at the nodes stays within limits in the exact steady state |

A `pipe-network` certificate claims a steady state of a water distribution
network, and may add limits on the pressure at its nodes. Schema: [`schemas/pipe-network.schema.json`](../../schemas/pipe-network.schema.json);
authoritative definitions: `Englib/Civil/Hydraulic/PipeNetwork.lean`,
`Englib/Civil/Hydraulic/PipeNetwork/SteadyState.lean`,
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
| `elevations` | `n` rationals | optional: elevation of each node, from the same level as the heads |
| `minPressureHead` | rational, or `n` entries (rational or `null`) | optional: least pressure head allowed |
| `maxPressureHead` | rational, or `n` entries (rational or `null`) | optional: largest pressure head allowed |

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
proof that it gives the same totals; 40,000 pipes take about 1 s of CPU time (quadratic law) or 7 s
(Hazen–Williams), with or without limits on the pressure.

## The pressure at the nodes

The *pressure head* at a node is its hydraulic head minus its elevation, `H − z`: the height of
water that the pressure can hold up (10 m are about 1 bar). A service needs a least value where
water is taken, and the pipes and taps a largest one. The values come from your rules or contract:
they are inputs, and Englib does not check them.

A limit given as one number holds at every junction, not at the reservoirs. A list has one entry
for each node, reservoirs included, and `null` where there is no limit, for example at a junction
where nobody takes water.

**By hand.** A tank with its water at 60 m feeds node 1, and node 1 feeds node 2. Each node takes
0.1 m³/s. The first pipe (`r = 100`) carries 0.2 and loses `100 × 0.2² = 4` m. The second
(`r = 200`) carries 0.1 and loses `200 × 0.1² = 2` m. The heads are 56 m and 54 m. With the ground
at 20 m and 30 m, the pressure heads are 36 m and 24 m: enough for a least value of 20 m. With
node 2 at 40 m, 14 m are left, and the checker says `node 2: the pressure head is 14 (head 54 minus
elevation 40), below the least allowed 20: 6 is missing`.

**What it proves.** The certified state meets the energy equation only within the tolerance, so its
heads are not exactly those of the network. The claim is about the **exact** steady state, over the
real numbers (`VerifiedPipeNetwork.service_pressure`):

* the network has exactly one exact steady state (`PipeNetwork.exists_steadyState`,
  `PipeNetwork.SteadyState.unique`);
* each certified head is within `J × tolerance` of the exact one, where `J` is the number of
  junctions (`PipeNetwork.SteadyState.head_dist_le`), for any resistances;
* at every node with a limit, the exact pressure head keeps it: the checker takes
  `J × tolerance` off the margin.

Why `J × tolerance`: take the nodes whose error is more than some level. No reservoir is among them,
so the exact and the certified flows out of this group are the same in total. Then the error cannot
drop by more than the tolerance along every pipe that leaves the group: all of them would carry more
water in one state than in the other. So the errors, sorted from 0, grow by steps of at most the
tolerance, and there are at most `J` steps. A chain of `J` pipes reaches the bound. With 1,000
junctions and a tolerance of 1e-6 m it is 1 mm.

This needs every junction to be linked to a reservoir by pipes. Without a link the pressure is not
determined, and the checker refuses the limits.

The answer is `pressure-ok` instead of `steady-state`, and names the node closest to its limit. A
limit is refused as **not proved** (outcome `not-proved`) when it is nearer to the certified
pressure than the error of the heads: solve the network more exactly, for a smaller tolerance. In
the other refusals of a limit, the exact state breaks it too.

**Not covered.** The limits hold for the demands of the certificate only: check the hour of the
largest demand for the least pressure, and the night (or no demand at all) for the largest. Only
the nodes are checked: put a node at each high point of a pipe. The head of the water's speed is
neglected. Pumps, valves, minor losses, leaks that grow with the pressure, a drained tank, fire
flow, broken pipes and transients (water hammer) are not in the model. Nothing is proved about the
distance of the flows from the exact ones.

`examples/python/pipe_network.py` and `examples/python/pipe_pressure.py` produce certificates: a
Newton solve in floating point, rational flows that satisfy continuity exactly on a spanning
forest of the reservoirs, and heads propagated exactly along it. In Python:

```python
from fractions import Fraction as F
from englib_cert import PipeNetwork, pipe_network_certificate

network = PipeNetwork(3, [(0, 1, F(100)), (1, 2, F(200))], {0: F(60)}, [F(0), F(1, 10), F(1, 10)],
                      elevations=[F(60), F(20), F(30)], min_pressure_head=F(20))
certificate = pipe_network_certificate(network)
```

**Error messages**: shape errors as for other kinds;
`pipes[j].resistance must be > 0`, `pipes[j]: endpoints coincide`,
`reservoirs: at least one reservoir is needed`, `reservoirs[t]: node i repeated`,
`continuity fails at junction i: outflow …, demand …`,
`heads[i] differs from the head of reservoir i`,
`pipes[j]: the head drop is …, but the hazen-williams law (version 1) gives about … for the
flow …: off by about …, more than the tolerance …`, `law: "…" version … is not known; known
laws: …`;
`node i: the pressure head is …, below the least allowed …: … is missing` (or `above the largest
allowed …: … too much`), `not proved: node i: the pressure head … and the limit … are too close to
tell: …`, `node i is not linked to a reservoir by pipes, so its pressure is not determined`,
`elevations: needed by the limits of the pressure …`, `elevations: given without a limit, …`,
`minPressureHead, maxPressureHead: no node has a limit, …`.
