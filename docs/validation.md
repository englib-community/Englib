# What each kind validates

Generated from `docs/validation.json` by `scripts/validation.py`; do not edit.

A certificate proves a claim about a model. For some kinds the model is only arithmetic (a formula applied to numbers), for others it rests on numbers that someone measured. The first is exact; the second holds **only where the measurements were made**. This page says which is which.

| Class | Kinds | Meaning |
|---|---|---|
| `validated` | 14 | has its own tests and range of validity, and refuses use outside it |
| `empirical` | 181 | uses measured or fitted numbers; `range` says which ones a `validity` block must cover |
| `law` | 65 | the arithmetic of a closed formula, with its assumptions in the documentation |
| `compliance` | 23 | a case meets a cited rule; the rule is data |
| `proof` | 204 | a mathematical fact about the data; there is no model to validate |

## Range of validity for measured numbers

47 of the 181 empirical kinds can carry a `validity` block, and the checker then refuses a certificate whose measured numbers lie outside the tests. Example (a car on a wet road; the friction was measured at speeds from 8 to 25 m/s and decelerations from 4 to 6 m/s²):

```json
{
  "kind": "braking", "speed": 14, "reaction": 1.5, "slowing": 5, "distance": 45,
  "validity": {
    "fields": ["speed", "slowing", "reaction"],
    "tests": [{"speed": 8, "slowing": 4, "reaction": 1}, {"speed": 25, "slowing": 6, "reaction": 2}]
  }
}
```

* The range is **computed from the tests** (the lowest and the highest value of each field), never declared.
* The fields must include every one listed below for the kind: leaving out the awkward one is refused.
* A certificate of such a kind without a `validity` block is still accepted, and the checker reports `"validity": "none"`; with `--require-range` it is refused.
* The range is a box, one field at a time (`Core.Validity`): an unusual combination of usual values is not detected. What the tests measured, and whether they were done well, is evidence that stays with the person who made them.

## `validated` (14)

Has its own tests and range of validity, and refuses use outside it.

`conformal-coverage`, `conformal-groups`, `containment`, `covering-array`, `design-of-experiments`, `fatigue`, `few-tests-validation`, `heat-exchanger`, `k-eff-validation`, `optimal-design`, `pipe-loss`, `pump`, `steam-generator`, `testability`

## `empirical` (181)

Uses measured or fitted numbers; `range` says which ones a `validity` block must cover.

| Kind | Fields that the `validity` block must cover |
|---|---|
| `aeration` | `kla`, `saturation`, `uptake` |
| `ald` | `growth` |
| `battery-pack` | *not chosen yet* |
| `bearing` | `rating` |
| `binding-fraction` | *not chosen yet* |
| `biofilter-load` | *not chosen yet* |
| `biogas` | `methaneYield`, `heatingValue` |
| `bioprint-shear` | *not chosen yet* |
| `boiler` | *not chosen yet* |
| `bone-strain` | *not chosen yet* |
| `box-model` | *not chosen yet* |
| `brake-power` | *not chosen yet* |
| `braking` | `slowing`, `speed`, `reaction` |
| `breguet-range` | *not chosen yet* |
| `build-time` | *not chosen yet* |
| `cancer-risk` | *not chosen yet* |
| `cardiac-output` | *not chosen yet* |
| `carrier-density` | *not chosen yet* |
| `casting-riser` | `factor` |
| `charge-time` | *not chosen yet* |
| `chemical-equilibrium` | *not chosen yet* |
| `chemostat-biomass` | *not chosen yet* |
| `chip-yield` | *not chosen yet* |
| `clock-bias` | *not chosen yet* |
| `column` | *not chosen yet* |
| `column-capacity` | *not chosen yet* |
| `combustion-air` | *not chosen yet* |
| `composite-modulus` | *not chosen yet* |
| `compost` | *not chosen yet* |
| `cornering` | `grip`, `speed` |
| `coulomb-blockade` | *not chosen yet* |
| `crack` | `shape`, `toughness`, `stress` |
| `crack-growth` | `toughness` |
| `creep-strain` | `modulus`, `timeConstant`, `stress`, `time` |
| `crew-duration` | *not chosen yet* |
| `crystal-size` | *not chosen yet* |
| `curvature-correction` | *not chosen yet* |
| `cutoff-grade` | *not chosen yet* |
| `dc-motor-speed` | `constant`, `torque` |
| `detection-limit` | *not chosen yet* |
| `diafiltration` | *not chosen yet* |
| `dose-accumulation` | *not chosen yet* |
| `dosing` | *not chosen yet* |
| `downstream-recovery` | *not chosen yet* |
| `drag-power` | `dragCoefficient`, `speed` |
| `drawbar-power` | *not chosen yet* |
| `drug-loading` | *not chosen yet* |
| `dry-slope` | `friction`, `depth`, `gradient` |
| `dye-dilution` | *not chosen yet* |
| `earned-value` | *not chosen yet* |
| `eclipse-battery` | *not chosen yet* |
| `eirp-limit` | *not chosen yet* |
| `electrowinning-mass` | *not chosen yet* |
| `end-of-life` | *not chosen yet* |
| `engine-efficiency` | *not chosen yet* |
| `enzyme-activity` | *not chosen yet* |
| `enzyme-rate` | `vmax`, `km`, `substrate` |
| `escape-speed` | *not chosen yet* |
| `ev-range` | `rolling`, `drag`, `speed` |
| `far-field` | *not chosen yet* |
| `fatigue-history` | *not chosen yet* |
| `fermenter-productivity` | *not chosen yet* |
| `fibre` | `attenuation`, `length` |
| `field-capacity` | *not chosen yet* |
| `film-thickness` | *not chosen yet* |
| `flame-temperature` | *not chosen yet* |
| `flash` | *not chosen yet* |
| `following` | `leaderBraking`, `followerBraking`, `reaction`, `speed` |
| `fuel-range` | *not chosen yet* |
| `gas-heating` | *not chosen yet* |
| `gauge-temperature` | *not chosen yet* |
| `glide-reach` | *not chosen yet* |
| `grade` | `rolling`, `grade` |
| `ground-sample` | *not chosen yet* |
| `hall-petch` | `friction`, `coefficient`, `grain` |
| `hazard` | *not chosen yet* |
| `heat-loss` | `cold`, `dew` |
| `helmert-fit` | *not chosen yet* |
| `horizon-range` | *not chosen yet* |
| `hot-water` | *not chosen yet* |
| `hydro-power` | `efficiency`, `lossCoefficient`, `flow`, `grossHead` |
| `implant-share` | *not chosen yet* |
| `infusion-dose` | *not chosen yet* |
| `irrigation` | `kc`, `et0`, `efficiency` |
| `lagoon-outflow` | *not chosen yet* |
| `lake-balance` | *not chosen yet* |
| `landfill-life` | *not chosen yet* |
| `langmuir-uptake` | `capacity`, `affinity`, `concentration` |
| `laplace-pressure` | *not chosen yet* |
| `lapse-stability` | *not chosen yet* |
| `lattice-match` | *not chosen yet* |
| `levelling-loop` | *not chosen yet* |
| `light-depth` | *not chosen yet* |
| `lighting-count` | *not chosen yet* |
| `machining-cost` | *not chosen yet* |
| `map-area` | *not chosen yet* |
| `mass-sensor` | *not chosen yet* |
| `mercator-scale` | *not chosen yet* |
| `monod-growth` | `muMax`, `halfSaturation`, `substrate` |
| `mooring-wind` | *not chosen yet* |
| `muscle-force` | *not chosen yet* |
| `orbit-period` | *not chosen yet* |
| `orbit-transfer` | *not chosen yet* |
| `order-cost` | *not chosen yet* |
| `oxide-reduction` | *not chosen yet* |
| `oxygen-sag` | *not chosen yet* |
| `packed-bed` | `voidFraction`, `particleDiameter`, `speed`, `density`, `viscosity` |
| `packing-density` | `porosity` |
| `passage-time` | *not chosen yet* |
| `pcr` | `efficiency` |
| `pest-balance` | *not chosen yet* |
| `photo-overlap` | *not chosen yet* |
| `piezo-stroke` | *not chosen yet* |
| `pipe-insulation` | `conductivity`, `outsideCoefficient`, `temperatureDifference` |
| `planet-temperature` | *not chosen yet* |
| `plume-ground` | `spreadY`, `spreadZ`, `wind`, `height` |
| `poiseuille-flow` | *not chosen yet* |
| `pv-string` | `beta`, `tmin` |
| `radiation-loss` | `emissivity`, `surface`, `surroundings` |
| `radio-link` | *not chosen yet* |
| `radioactive-decay` | *not chosen yet* |
| `rain-harvest` | *not chosen yet* |
| `rankine-cycle` | *not chosen yet* |
| `reactor-conversion` | *not chosen yet* |
| `reactor-temperature` | *not chosen yet* |
| `recycling` | *not chosen yet* |
| `recycling-cap` | *not chosen yet* |
| `regen-energy` | *not chosen yet* |
| `remediation` | *not chosen yet* |
| `retaining-wall` | `k`, `friction` |
| `reverberation` | *not chosen yet* |
| `reverse-osmosis` | `permeability`, `pressure`, `concentration`, `temperature` |
| `road-power` | `rolling`, `drag`, `speed` |
| `rocket-delta-v` | *not chosen yet* |
| `rocket-thrust` | *not chosen yet* |
| `rollover-threshold` | *not chosen yet* |
| `rtd-temperature` | `coefficient`, `resistance` |
| `runoff` | *not chosen yet* |
| `screening-hits` | *not chosen yet* |
| `settling-capture` | `diameter`, `viscosity`, `flowSpeed` |
| `silo-pressure` | `friction`, `depth` |
| `slope-reduction` | *not chosen yet* |
| `sludge-age` | *not chosen yet* |
| `solar-efficiency` | *not chosen yet* |
| `solar-gain` | `shading`, `transmittance`, `irradiance` |
| `space-charge` | *not chosen yet* |
| `speedometer-error` | *not chosen yet* |
| `sprayer` | *not chosen yet* |
| `spring` | `modulus`, `correction`, `allowed` |
| `stagnation-temperature` | *not chosen yet* |
| `stall` | `liftCoefficient`, `density`, `speed` |
| `sterile-release` | *not chosen yet* |
| `sterilization` | *not chosen yet* |
| `stimulus-current` | *not chosen yet* |
| `strain-gauge` | `gaugeFactor`, `strain` |
| `stream-mix` | *not chosen yet* |
| `stretch-resistance` | *not chosen yet* |
| `sustainable-harvest` | *not chosen yet* |
| `thermal-shock` | `modulus`, `expansion`, `strength`, `jump` |
| `tractive-force` | `efficiency`, `ratio` |
| `transformer-efficiency` | `ironLoss`, `copperLoss`, `load` |
| `treatment-train` | *not chosen yet* |
| `true-airspeed` | *not chosen yet* |
| `tunnel-current` | *not chosen yet* |
| `turbine` | *not chosen yet* |
| `turn-radius` | *not chosen yet* |
| `ultrasound-echo` | *not chosen yet* |
| `ventilation-flow` | *not chosen yet* |
| `venturi-flow` | `dischargeCoefficient`, `beta`, `pressureDifference` |
| `vortex-shedding` | `strouhal`, `diameter` |
| `voyage-fuel` | *not chosen yet* |
| `wash-stages` | *not chosen yet* |
| `water` | *not chosen yet* |
| `wave-speed` | *not chosen yet* |
| `weibull-survival` | `referenceVolume`, `referenceStress`, `volume`, `stress` |
| `wet-steam` | *not chosen yet* |
| `wet-turbine` | *not chosen yet* |
| `wetland-outflow` | *not chosen yet* |
| `wheatstone-bridge` | *not chosen yet* |
| `wood-shrinkage` | *not chosen yet* |
| `yield-balance` | *not chosen yet* |

## `law` (65)

The arithmetic of a closed formula, with its assumptions in the documentation.

`adc-resolution`, `amplifier`, `ballast-capacity`, `beam`, `betz-limit`, `bill`, `box-gap`, `box-stack`, `bragg`, `break-even`, `cable`, `cables`, `cantilever-frequency`, `capture-intensity`, `carbon-abatement`, `carbon-nitrogen`, `chute-slide`, `confinement-energy`, `contour`, `conveyor`, `cost-index`, `crash-pulse`, `deadweight`, `diffusion-time`, `dive-depth`, `divider`, `draught`, `drying-water`, `elastic-strain`, `endowment-spending`, `energy-payback`, `equipment-effectiveness`, `fit`, `floating`, `forward-rate`, `frame`, `froude-model`, `fuel-co2`, `gate-budget`, `hover-cushion`, `hull-girder`, `instrument-lag`, `joint-group`, `landauer`, `light-tie`, `line-loss`, `lithography-resolution`, `load-power`, `loan`, `loop-load`, `microchannel-flow`, `particle-diffusion`, `plate-capacitor`, `real-rate`, `risk-reserve`, `savings-goal`, `scaffold`, `shaft-strength`, `similitude`, `specific-surface`, `step-response`, `stiff-tie-mass`, `switching-power`, `torsion-box`, `trim-change`

## `compliance` (23)

A case meets a cited rule; the rule is data.

`air-quality`, `bolts`, `capital-ratio`, `concrete-section`, `core-cooling`, `derating`, `design-code`, `drinking-water`, `egress-width`, `footing`, `joists`, `lifts`, `main-circuit`, `nasa-credibility`, `noise-dose`, `nuclear-steel`, `operating-range`, `pcmm`, `rc-interaction`, `risk-informed-credibility`, `storeys`, `vessel`, `worker-dose`

## `proof` (204)

A mathematical fact about the data; there is no model to validate.

`ac-grid`, `ac-power-flow`, `activation-times`, `aloha-throughput`, `amdahl-speedup`, `area-metric`, `assembly`, `assurance-case`, `availability`, `bar-error`, `bond-price`, `brick-error`, `buckling`, `budget`, `calibration-chain`, `calibration-line`, `capacity`, `capacity-design`, `cardiac-bath-convergence`, `cardiac-ep-convergence`, `cash-flow`, `cfg-ambiguous`, `cfg-ll1`, `cfg-lr1`, `cfg-useful`, `circuit`, `circuit-topology`, `clash`, `cnc-program`, `cohort-convergence`, `combinations`, `compound-return`, `conformal-alarm`, `conformal-risk-control`, `conformal-shift-monitor`, `controllability`, `critical-speeds`, `ctlti-bounded-real`, `ctlti-h2`, `ctlti-invariant-ellipsoid`, `ctlti-lyapunov`, `ctlti-passivity`, `ctlti-popov`, `ctlti-sector`, `dc-power-flow`, `dimension-chain`, `dlti-bounded-real`, `dlti-contraction`, `dlti-dwell-time`, `dlti-dwell-time-disturbance`, `dlti-h2`, `dlti-invariant-ellipsoid`, `dlti-lqr`, `dlti-lyapunov`, `dlti-passivity`, `dlti-sector`, `dlti-small-gain`, `dlti-switched-invariant-ellipsoid`, `dlti-switched-lyapunov`, `drift`, `dt-sos-lyapunov`, `elastic-brick-error`, `elastic-tri-error`, `equations`, `erlang`, `error-accumulation`, `error-rate-bound`, `evacuation`, `expected-loss`, `explicit-step`, `failure-probability-bound`, `failure-rate-bound`, `failure-tolerance`, `fault-spread`, `fault-tree`, `feature-control`, `feedback-linearization`, `fixed-point-controller`, `float-error-bound`, `flow-network-balance`, `fmea`, `forced-vibration`, `formula-cases`, `frame-capacity-design`, `frame-collapse`, `frame-ductile`, `frame-removal`, `frequency-bands`, `frequency-response`, `friction-contact`, `grid-cascade`, `grid-convergence`, `guccione-stress`, `guccione-uniaxial`, `heart-rate-range`, `insurance-pool`, `integer-cases`, `integer-ranges`, `k-eff-bounds`, `laminate`, `linear-system`, `link-window`, `linkage`, `linkage-forces`, `logic`, `logic-arithmetic`, `logic-equivalence`, `logic-levels`, `logic-property`, `logic-schematic`, `lp-optimal`, `machines`, `manufactured-solution`, `mealy-equivalence`, `measurement-uncertainty`, `mesh-quality`, `mix-ups`, `modal-combination`, `mode-frequencies`, `mode-residuals`, `model-references`, `mold-part`, `motion-profile`, `net-graph-bounds`, `net-graph-deployed`, `net-graph-float-bounds`, `net-graph-proof`, `net-graph-slopes`, `neural-loop`, `niederer-benchmark`, `normalized-equation`, `nyquist-rate`, `onnx-vnnlib-proof`, `order-of-accuracy`, `paired-comparison`, `parcel-area`, `pi-groups`, `pid`, `pipe-network`, `plastic-collapse`, `plate-error`, `polygon-section`, `portfolio-risk`, `potential-network`, `print-program`, `quantise-error`, `quantized-graph-proof`, `quantized-net-bounds`, `quantized-net-gap`, `queue`, `queue-delay`, `ramp`, `relu-bounds`, `relu-deployed`, `relu-equivalence`, `relu-float-bounds`, `relu-float-gap`, `relu-proof`, `repetition-code`, `requirements`, `response-time-jitter`, `risk`, `robust`, `root`, `route`, `sampling`, `schedule`, `servo-tracking`, `shakedown`, `single-points`, `sliding-mode`, `smoothing-radius`, `sos-lyapunov`, `sos-region`, `space-frame`, `spanner-swing`, `spares`, `sparse-model`, `sparse-system`, `state-machine`, `static-equilibrium`, `storage`, `stress-field`, `tolerance`, `tool-room`, `tools`, `trade-off`, `trajectory`, `traverse`, `tree-ensemble-proof`, `tri-error`, `trilateration`, `truss-certificate`, `truss-design`, `truss-stability`, `uncertainty-budget`, `unit-consistency`, `upwind-courant`, `validation-comparison`, `variety-reduction`, `vibration-decay`, `vibration-frequency`, `vnnlib-proof`, `weight-balance`
