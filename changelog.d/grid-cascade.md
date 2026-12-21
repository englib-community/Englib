- Cascading outages of a power grid. `Electrical.Power.Cascade`: stages of a cascade in the DC
  model, each a power flow with its lines out; the flows of a stage are unique
  (`DCGrid.State.ValidOut.flow_unique`), so the lines that trip do not depend on the solver;
  the check `DCGrid.cascadeBQ` is sound (`DCGrid.cascade_of_cascadeBQ`). New kind
  `grid-cascade`: after some lines are lost, the cascade stops within the limits, the slack's
  range and a bound on the load shed. Python: `grid_cascade` (the cascade followed exactly, islands
  balanced by shedding in proportion), `grid_cascade_certificate`; example `grid_cascade.py`.
