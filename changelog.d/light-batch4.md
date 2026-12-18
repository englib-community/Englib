- Light checker: 29 more checker modules run without Mathlib (echo, composites, treatment trains,
  parcels, Breguet range, reactors, clock bias, radio links, cantilevers, mass sensors, Mercator
  scale, fatigue, footings, drift, k-effective, gas heating, flame temperature, cardiac
  electrophysiology, reinforced concrete interaction, plane and space frames, truss design,
  logic equivalence, arithmetic and properties, circuits and fault trees); their theorems about
  verified certificates are in `Meaning`.
  - New `Defs` for `Englib.Biomedical.Imaging`, `Englib.Materials.Composites`,
    `Englib.Chemical.WaterTreatment`, `Englib.Geomatic.Shoelace`, `Englib.Materials.Fatigue`,
    `Englib.Control.Drift`, `Englib.Resources.Nuclear.KEff`, `Englib.Civil.Truss.Equilibrium`,
    `Englib.Core.Reliability.FaultTree` and `Englib.Core.Reliability.SinglePoint`; copies over
    `Rat` in `Core.Gas`, `Core.Gas.Mixture`, the flame temperature, concrete interaction, frame,
    truss strength and circuit models, each with its theorem `xQ_eq` (or `xQ_iff`).
  - `Boundary.Admissible` and `TrussSolution` moved to the truss `Defs` (same names);
    `Admissible` needs only `[Zero R]`.
  - The LRAT checks of logic equivalence, k-induction, properties and adder claims
    (`equivOk`, `seqOk`, `propOk`, `arithOk2`) moved to the `Defs` of their models (same names).
  - `FaultTree.singlePoints` keeps the first of repeated events with core Lean's `eraseDups`
    (Mathlib's `dedup` kept the last); the list holds the same events.
