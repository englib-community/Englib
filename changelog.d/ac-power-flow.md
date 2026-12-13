- Electrical: AC power flow (`Electrical.Power.PowerFlow`, kind `ac-power-flow`): for every
  load in its range, exactly one set of bus voltages in a box around a solver's answer solves
  the AC power-flow equations (slack, PQ and PV buses; Krawczyk test). The checker builds the
  equations itself; they are proved equal to the powers of `ACGrid`. Producer
  `power_flow_certificate`, example `examples/python/power_flow.py`.
- A field's checker may import the checkers of `Cert/Core/` (to share their diagnostics).
