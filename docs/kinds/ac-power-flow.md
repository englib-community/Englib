# AC power-flow certificates

| `kind` | Claim |
|---|---|
| `"ac-power-flow"` | for every load in its range, exactly one set of bus voltages in a box around a solver's answer solves the AC power-flow equations |

A power-flow program stops when the mismatch of its voltages is small. That alone does not show
that an exact solution exists nearby, nor that it is the only one there: a grid can have two
operating points close together near its loading limit. An `ac-power-flow` certificate proves
both, with the Krawczyk test, and for every load in a range at once.

Each bus gives its `type` and what is given about it:

- `slack`: the `voltage` `{re, im}` (the reference bus; at least one is needed);
- `pq`: the ranges `active` and `reactive` `[lo, hi]` of the power it sends into the grid (a
  load sends a negative power);
- `pv`: the range `active` and the range `magnitude` of its voltage (a generator holding its
  voltage).

It also gives its box, `re` and `im` (ranges of the real and imaginary parts of its voltage), and
the solver's `guess` `[re, im]`, which must lie in the box. A line gives its buses `u`, `v`, its
resistance `r` and its reactance `x`, per unit; lines have no capacitance. `inverse` is an
approximate inverse of the Jacobian at the guess, `2n × 2n`: the unknowns are the real parts of
the buses, then their imaginary parts; the equations are the first of each bus (`re`, or the
active power), then the second (`im`, the reactive power, or the squared magnitude).

**What it proves**: for every given values within their ranges, exactly one voltage vector in the
box solves the power-flow equations of the model `ACGrid`. Nothing but the grid and the given
values is trusted: the checker builds the equations itself.

**What it does not prove**: that the operating point is stable, that voltages and currents are
within limits (the [`ac-grid`](ac-grid.md) kind checks those for one state), nor that a
generator stays within its reactive limits (if it does not, its bus becomes `pq` and that is
another certificate). A refusal does not show that there is no solution: the box may be too
wide or too narrow for the guess and inverse given.

Schema: [`schemas/ac-power-flow.schema.json`](../../schemas/ac-power-flow.schema.json);
authoritative definitions: `Englib/Electrical/Power/PowerFlow.lean`,
`Englib/Core/Equations/Krawczyk.lean`, `Englib/Cert/Electrical/Power/PowerFlow.lean`.
