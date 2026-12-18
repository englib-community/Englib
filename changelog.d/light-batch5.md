- Light checker: every kind runs without Mathlib (405 of 405). The last 39 kinds, converted by
  hand: vibration (forced, decay, frequency), feedback linearization, controllability, dwell
  times, invariant ellipsoids, fixed points, servos, H-infinity and H2, sector and Popov
  criteria, sums of squares (continuous and discrete), response times, linear systems, potential
  networks and linear programs, structural stability and buckling, frequency bands, modal
  frequencies and buckling modes, load combinations, plastic collapse, steam (`water`, boilers,
  turbines, wet turbines), Rankine cycles, plate, brick and triangle error bounds, truss
  stability, pipe networks and validated subcriticality. Their theorems about verified
  certificates are in `Meaning`.
  - `MatQ.Enum` gains `pos` (an element's place in the list) and instances for pairs `α × β`;
    `MatQ.memo` works over any such index types; new `MatQ.card_filter_eq_countP`.
  - `SwitchedLyapunovCertQ` and `LyapunovCertQ.decayMatrix` take any index type of modes.
  - New `Defs` for `Englib.Control.Sector.Continuous`, `Englib.Control.Sector.Popov`,
    `Englib.Control.ResponseTime`, `Englib.Core.Linear.VerifiedSolve`, `Englib.Core.Linear.Program`,
    `Englib.Core.Structure.Stability` (`LDLCertQ`), `Englib.Core.Structure.Envelope`,
    `Englib.Core.Structure.LimitAnalysis`, `Englib.Civil.Truss.Assembly` and
    `Englib.Civil.Hydraulic.PipeNetwork`; the sums-of-squares certificates over `Rat` and
    `gramQ`; `Turbine.SecondLawQ` and `WetTurbine.CheckQ` for steam; `eta2Q` and `goalValQ` for
    plates and bricks; the checks of triangle meshes (`HyperTri.Mesh.ok`, `okPar`, `eta2Par`,
    `goalPoly`, `restPoly`) moved to their `Defs` (same names), with a new `goalEstQ`.
  - `Par.sum` moved to `Englib.Core.Parallel.Defs` and needs only `Add` and `Zero`.
  - `HeadLossLaw.quadraticV1`, `hazenWilliamsV1` and `known` moved to the law's `Defs` (same
    names).
  - The verified certificates of truss stability, pipe networks, nuclear validation, triangle
    errors, steam and Rankine cycles keep the checked conditions over `Rat`; `Meaning` builds the
    model's objects from them (`VerifiedPipeNetwork.N`, `VerifiedValidation.app`, …) and states
    the same theorems as before. New `Boundary.loadCarrying_of_rigidBase_rows` (the support
    left inverse over some of the restrained directions).
