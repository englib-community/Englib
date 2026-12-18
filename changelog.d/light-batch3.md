- Light checker: 49 more checker modules run without Mathlib (among them FMEA, risk, budgets,
  calibration chains, tool rooms, spanner swings, testability, assembly, logic, netlists, circuit
  topology, flow balance, modal combination, polygon sections, validation and verification,
  dimension chains, sampling plans, quantities, hazard quotients, plumes, insulation, worker
  doses and several materials and geomatics kinds); their theorems about verified certificates
  are in `Meaning`.
  - `circuit-topology` computes the current of every cable in one backward pass over the nodes
    (`Topo.Net.flowArray`, proved equal to `flow`), instead of a recursion per node.
  - `VerifiedRisk.accident_le` states the accident chance with the causes as lists
    (`causes.map List.toFinset`).
  - The model `Englib.Core.Modes.Combination` checks in seconds: the bounds of `ρ` go through
    `rhoLoOf` and `rhoHiOf`, so the kernel no longer evaluates `Nat.sqrt` while comparing the
    core and Mathlib instances.
  - New `Defs` for `Englib.Manufacturing.Additive`, `Englib.Manufacturing.Machining` and
    `Englib.Nanotechnology.AtomicLayer`; more hand-written copies over `Rat` in other models,
    each with its theorem `xQ_eq`.
