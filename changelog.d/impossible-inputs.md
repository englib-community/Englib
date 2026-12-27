- **The checker refuses inputs that no real thing can have, and claims about nothing.** It accepted some
  certificates whose theorem was true of the formula and useless to an engineer: an efficiency of 90 (meant as 90%),
  a depth below 0, a report with no item. **Version 0.9.4 accepts all of these, except where noted.** Look first at these, where a normal mistake can give a
  wrong "proved": a percentage written as 90 in place of 0.9; the natural frequencies of a structure that is not stable
  (`mode-frequencies`, `frequency-bands`); the area of a parcel whose corners are in a wrong order (`parcel-area`); a
  formula that has no value somewhere (`measurement-uncertainty`); a part or a rating given twice (`operating-range`,
  `machines`, `tool-room`). To be sure, check your certificates again with this version. A certificate with possible
  values keeps its answer. The verified
  certificates keep the proof (`Possible`), and each page says what is refused.
  - **A share outside 0 to 1**, often a percentage, made the claim false in `charge-time`, `chute-slide`,
    `column-capacity`, `crystal-size`, `cutoff-grade`, `diafiltration`, `eclipse-battery`, `electrowinning-mass`,
    `endowment-spending`, `expected-loss`, `field-capacity`, `hydro-power`, `lighting-count`, `pcr`,
    `planet-temperature`, `rain-harvest`, `reactor-temperature` and `regen-energy`; `engine-efficiency`,
    `solar-efficiency` and `recycling` refuse data that give a share above 1, and `compound-return` a loss of more
    than everything.
  - **A negative amount** passed a limit in `aeration`, `biofilter-load`, `bolts`, `box-model`, `box-stack`,
    `build-time`, `cables`, `cancer-risk`, `capital-ratio`, `combustion-air`, `compost`, `concrete-section`,
    `cost-index`, `coulomb-blockade`, `deadweight`, `detection-limit`, `dive-depth`, `drying-water`, `earned-value`,
    `egress-width`, `enzyme-activity`, `fermenter-productivity`, `fibre`, `following`, `fuel-co2`, `grade`,
    `ground-sample`, `hazard`, `irrigation`, `lifts`, `light-depth`, `logic-levels` (the margin), `logic-schematic`
    (times), `loop-load`, `machining-cost`, `muscle-force`, `order-cost`, `oxide-reduction`, `radiation-loss` (a
    temperature in °C), `radio-link` (a sensitivity in dBm), `retaining-wall`, `reverse-osmosis`, `rocket-thrust`,
    `runoff`, `settling-capture`, `sludge-age`, `solar-gain`, `sprayer`, `stall`, `stiff-tie-mass`, `stream-mix`,
    `switching-power`, `tool-room`, `ventilation-flow` and `vortex-shedding`; and a disturbance of negative size in
    `dlti-invariant-ellipsoid`, `ctlti-invariant-ellipsoid`, `dlti-switched-invariant-ellipsoid` and
    `servo-tracking`. `ramp`, `torsion-box` and `thermal-shock` now hold a negative slope, torque or temperature
    jump to the same limit as a positive one.
  - **Made-up values**: `measurement-uncertainty` accepted a formula with the logarithm of a negative number, or
    with an input that the certificate does not list (`VerifiedUncertainty.defined`); `mode-frequencies` and
    `frequency-bands` accepted an unstable structure, whose growing modes were counted as 0 Hz or left out
    (`VerifiedModeFrequencies.steady`, `VerifiedFrequencyBands.steady`); `parcel-area` gave an area for corners out
    of order, where sides cross (`VerifiedParcel.uncrossed`); `guccione-stress` accepted a deformation that turns
    the material inside out.
  - **Empty claims**: a range with its ends the wrong way round in `divider`, and in the constraints of
    `capacity-design` (not in 0.9.4); a factor of 0 or below in the amplified groups of `capacity-design` (not in
    0.9.4); a coverage factor of 0 in `calibration-chain` and `uncertainty-budget`; `modulusBits` 0 in
    `logic-arithmetic`; a ratio of 0 in `vessel`; a steam constant of 0 in `containment`; a limit without a value in
    `machines`; no claim at all in `frequency-bands`, `logic-property` and `net-graph-slopes` (not in 0.9.4); no
    start of a fault or no hazard in `fault-spread`; and nothing to check (no part, item, box, zone, state or
    equation) in `bill`, `box-stack`, `capacity-design`, `clash`, `dc-power-flow` (generators), `feature-control`,
    `float-error-bound`, `fixed-point-controller`, `flow-network-balance`, `forced-vibration`,
    `frame-capacity-design`, `logic-schematic`, `machines`, `mix-ups`, `model-references`, `normalized-equation` and
    `pi-groups` (these two not in 0.9.4), `operating-range`, `static-equilibrium`, `unit-consistency`,
    `vibration-decay`, `dlti-lyapunov`, `ctlti-lyapunov`, `dlti-switched-lyapunov`, `dlti-bounded-real`,
    `ctlti-bounded-real`, `dlti-h2`, `ctlti-h2`, `dlti-lqr`, `dlti-passivity`, `ctlti-passivity`, `dlti-sector`,
    `ctlti-sector`, `ctlti-popov`, `dlti-dwell-time`, `dlti-dwell-time-disturbance` and `response-time-jitter`.
  - **Conflicting data**: something named twice with different values in `logic-schematic` (delays), `machines`,
    `operating-range`, `spanner-swing`, `state-machine` and `tool-room`, where only one of the two was used; and a
    rating in another unit than its place in `operating-range`.
