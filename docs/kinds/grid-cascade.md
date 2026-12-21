# Grid cascade certificates

| `kind` | Claim |
|---|---|
| `"grid-cascade"` | after some lines of a power grid are lost, the cascade of trips stops, with the load shed within a bound |

A `grid-cascade` certificate gives the grid in the DC model (`lines` with `u`, `v`,
`susceptance` and thermal `limit`; the `slack` bus; the base `injections`, generation minus
load), the lines lost at the start (`initial`, indices from 0), the range of the slack's
injection (`slackMin`, `slackMax`), the greatest load shed (`maxShed`) and the `stages`: the
injections of each stage (after any load shed or generation cut) and its bus angles. Schema:
[`schemas/grid-cascade.schema.json`](../../schemas/grid-cascade.schema.json); definitions:
`Englib/Electrical/Power/Cascade.lean`, `Englib/Cert/Electrical/Power/Cascade.lean`.

The checker works out the lines out of each stage: those lost at the start, then, after each
stage, every line in service whose flow is over its limit. **What it proves**
(`VerifiedGridCascade.cascade`): every stage is a DC power flow with its lines out and its
injections; the injections only come down (load shed, generation cut, never more power); the
slack's injection stays in its range; the last stage has every line in service within its limit
(the cascade stops); and the load shed there is at most `maxShed`. The flows of each stage are
the only ones for its lines out and injections (`VerifiedGridCascade.flow_unique`), so the lines
that trip are the grid's, not the solver's.

Not checked: the DC model itself (no losses, voltages at 1 p.u., no reactive power, voltage or
angle stability, no frequency); the trip rule, which stands for the protection settings (all
lines over their limit trip at once at the end of a stage; real relays have delays and thermal
margins, so cite the settings and the limits used); and the load shed and generation cut of
each stage, which are the certificate's (an operator's plan or an automatic scheme), checked
only to reduce injections.
