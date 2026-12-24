- **`capacity-design`: linear constraints on the fuse forces.** A certificate may give
  `constraints` (`lower ≤ Σ factor · force ≤ upper`: an equilibrium, a mechanism, a bound from
  an analysis); the parts are then checked over the fuse forces within the overstrength that
  satisfy them all, each part proving its bound with `multipliers` of the constraints (a dual
  solution of the linear program of its largest and smallest demand), checked exactly
  (`Hierarchy.Design.constrained_parts`). Python: `capacity_design_certificate(...,
  constraints=)`, `constraint_multipliers` (SciPy), `constrained_bounds`.
