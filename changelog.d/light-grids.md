- Light checker: ODE trajectories in new coordinates and power grids without Mathlib.
  - `ode-trajectory` runs without Mathlib: `Core.ODE.Matrix`, `Core.ODE.Coord` and
    `Core.ODE.Path` have `Defs` with copies over `Rat`, and the decisions of their checks too
    (tables compared entry by entry).
  - The AC grid, AC power flow and DC power flow checks run without Mathlib: `Core.FlowNetwork`,
    `Electrical.Power.ACGrid`, `Electrical.Power.PowerFlow` and `Electrical.Power.DCPowerFlow`
    have `Defs`. Their theorems about verified certificates are in `Meaning`.
  - `DCGrid` and `DCGrid.State` need only `0` and `<` on their numbers. New one-pass checks
    `DCGrid.State.validB`, `validWithoutB` and `validForB`, `DCGrid.n1SecureB` and
    `DCGrid.genSecureB`, each proved to mean its property (`validB_iff`, …). A verified DC
    power flow certificate holds these checks; `VerifiedDCPowerFlow.n1Secure` and the other
    theorems still state the properties.
  - `scripts/lightify.py` splits models generic over a field with section variables
    (`variable (g : ACGrid n K)`), renames calls by dot notation on any value and on qualified
    names, keeps the names of structure fields, cuts `∑ j, if … then … else …` right, and
    no longer stacks empty sections.
