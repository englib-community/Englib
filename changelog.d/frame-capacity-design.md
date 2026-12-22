- Capacity design of plane frames with demands proved from equilibrium.
  `Civil.Frame.CapacityDesign`: a free body (multipliers of the equilibrium equations of some
  members and nodes, a virtual displacement) proves a protected part's demand equal to its
  expression in the hinge moments and load factors in every state in equilibrium with the loads
  (`Frame.evalT_eq_of_identityB`); with the capacity design check, every protected part holds
  whenever the fuses are within their overstrength (`Frame.capacity_holds`). New kind
  `frame-capacity-design`. Python: `frame_capacity_design` (the expressions and free bodies by an
  exact solve), `frame_capacity_certificate`; example `frame_capacity_design.py`.
