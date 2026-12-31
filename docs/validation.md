# What each kind validates

Generated from `docs/validation.json` by `scripts/validation.py`; do not edit.

A certificate proves a claim about a model. For some kinds the model is only arithmetic (a formula applied to numbers), for others it rests on numbers that someone measured. The first is exact; the second holds **only where the measurements were made**. This page says which is which.

| Class | Kinds | Meaning |
|---|---|---|
| `validated` | 14 | has its own tests and range of validity, and refuses use outside it |
| `empirical` | 133 | uses measured or fitted numbers; `range` says which ones a `validity` block must cover |
| `law` | 112 | the arithmetic of a closed formula, with its assumptions in the documentation |
| `compliance` | 24 | a case meets a cited rule; the rule is data |
| `proof` | 204 | a mathematical fact about the data; there is no model to validate |

## Range of validity for measured numbers

103 of the 133 empirical kinds can carry a `validity` block, and the checker then refuses a certificate whose measured numbers lie outside the tests. Example (a car on a wet road; the friction was measured at speeds from 8 to 25 m/s and decelerations from 4 to 6 m/s²):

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

## `empirical` (133)

Uses measured or fitted numbers; `range` says which ones a `validity` block must cover.

| Kind | Fields that the `validity` block must cover |
|---|---|
| `aeration` | `kla`, `saturation`, `uptake` |
| `ald` | `growth` |
| `battery-pack` | *not chosen yet* |
| `bearing` | `rating` |
| `binding-fraction` | `kd`, `concentration` |
| `biofilter-load` | *not chosen yet* |
| `biogas` | `methaneYield`, `heatingValue` |
| `bioprint-shear` | `viscosity`, `flow` |
| `boiler` | `feedPressure`, `feedTemperature`, `steamPressure`, `steamTemperature` |
| `bone-strain` | *not chosen yet* |
| `box-model` | `wind`, `mixingHeight` |
| `brake-power` | `hull`, `openWater`, `rotative`, `speed` |
| `braking` | `slowing`, `speed`, `reaction` |
| `breguet-range` | `liftToDrag`, `fuelConsumption`, `speed` |
| `cancer-risk` | `slopeFactor`, `concentration` |
| `cardiac-output` | *not chosen yet* |
| `casting-riser` | `factor` |
| `charge-time` | `efficiency`, `power` |
| `chemical-equilibrium` | *not chosen yet* |
| `chemostat-biomass` | `muMax`, `halfSaturation`, `yield`, `dilution` |
| `chip-yield` | `density` |
| `column` | *not chosen yet* |
| `column-capacity` | `capacity` |
| `combustion-air` | *not chosen yet* |
| `compost` | *not chosen yet* |
| `cornering` | `grip`, `speed` |
| `crack` | `shape`, `toughness`, `stress` |
| `crack-growth` | `toughness` |
| `creep-strain` | `modulus`, `timeConstant`, `stress`, `time` |
| `crew-duration` | `productivity` |
| `crystal-size` | `shapeFactor` |
| `curvature-correction` | *not chosen yet* |
| `cutoff-grade` | `recovery`, `price` |
| `dc-motor-speed` | `constant`, `torque` |
| `detection-limit` | `sigma`, `slope`, `concentration` |
| `diafiltration` | `sieving` |
| `dosing` | `dose`, `keepLow`, `keepHigh` |
| `drag-power` | `dragCoefficient`, `speed` |
| `drawbar-power` | `efficiency`, `speed` |
| `drug-loading` | *not chosen yet* |
| `dry-slope` | `friction`, `depth`, `gradient` |
| `dye-dilution` | *not chosen yet* |
| `eclipse-battery` | `efficiency`, `depth` |
| `electrowinning-mass` | `efficiency`, `current` |
| `enzyme-activity` | `rate`, `time` |
| `enzyme-rate` | `vmax`, `km`, `substrate` |
| `ev-range` | `rolling`, `drag`, `speed` |
| `fatigue-history` | *not chosen yet* |
| `fermenter-productivity` | *not chosen yet* |
| `fibre` | `attenuation`, `length` |
| `field-capacity` | `efficiency`, `speed` |
| `film-thickness` | `rate`, `time` |
| `flame-temperature` | `airRatio`, `inletTemperature` |
| `flash` | *not chosen yet* |
| `following` | `leaderBraking`, `followerBraking`, `reaction`, `speed` |
| `fuel-range` | `consumption`, `speed` |
| `gas-heating` | `t1`, `t2`, `p1`, `p2` |
| `glide-reach` | `glideRatio` |
| `grade` | `rolling`, `grade` |
| `hall-petch` | `friction`, `coefficient`, `grain` |
| `heat-loss` | `cold`, `dew` |
| `helmert-fit` | *not chosen yet* |
| `hot-water` | `efficiency` |
| `hydro-power` | `efficiency`, `lossCoefficient`, `flow`, `grossHead` |
| `implant-share` | *not chosen yet* |
| `infusion-dose` | *not chosen yet* |
| `irrigation` | `kc`, `et0`, `efficiency` |
| `lagoon-outflow` | `rate`, `detention` |
| `lake-balance` | `decay` |
| `landfill-life` | *not chosen yet* |
| `langmuir-uptake` | `capacity`, `affinity`, `concentration` |
| `lattice-match` | *not chosen yet* |
| `light-depth` | `attenuation`, `depth` |
| `lighting-count` | `utilisation`, `maintenance` |
| `machining-cost` | `speed` |
| `monod-growth` | `muMax`, `halfSaturation`, `substrate` |
| `mooring-wind` | `coefficient`, `wind` |
| `oxide-reduction` | `temperature` |
| `oxygen-sag` | `deoxygenation`, `reaeration`, `time` |
| `packed-bed` | `voidFraction`, `particleDiameter`, `speed`, `density`, `viscosity` |
| `packing-density` | `porosity` |
| `pcr` | `efficiency` |
| `pest-balance` | `growth`, `attack`, `conversion`, `death` |
| `piezo-stroke` | `coefficient`, `voltage` |
| `pipe-insulation` | `conductivity`, `outsideCoefficient`, `temperatureDifference` |
| `planet-temperature` | `albedo`, `emissivity` |
| `plume-ground` | `spreadY`, `spreadZ`, `wind`, `height` |
| `pv-string` | `beta`, `tmin` |
| `radiation-loss` | `emissivity`, `surface`, `surroundings` |
| `rain-harvest` | `coefficient`, `rainfall` |
| `rankine-cycle` | `pressure`, `steamTemperature`, `condenserTemperature` |
| `reactor-conversion` | `rateConstant`, `residenceTime` |
| `reactor-temperature` | `cooling`, `feedTemperature`, `coolantTemperature` |
| `regen-energy` | `efficiency`, `fromSpeed` |
| `remediation` | `rate`, `time` |
| `retaining-wall` | `k`, `friction` |
| `reverberation` | *not chosen yet* |
| `reverse-osmosis` | `permeability`, `pressure`, `concentration`, `temperature` |
| `road-power` | `rolling`, `drag`, `speed` |
| `rtd-temperature` | `coefficient`, `resistance` |
| `runoff` | *not chosen yet* |
| `screening-hits` | *not chosen yet* |
| `settling-capture` | `diameter`, `viscosity`, `flowSpeed` |
| `silo-pressure` | `friction`, `depth` |
| `sludge-age` | *not chosen yet* |
| `solar-efficiency` | `irradiance` |
| `solar-gain` | `shading`, `transmittance`, `irradiance` |
| `space-charge` | `voltage`, `thickness`, `mobility` |
| `sprayer` | *not chosen yet* |
| `spring` | `modulus`, `correction`, `allowed` |
| `stall` | `liftCoefficient`, `density`, `speed` |
| `sterile-release` | *not chosen yet* |
| `sterilization` | *not chosen yet* |
| `stimulus-current` | `rheobase`, `chronaxie`, `width` |
| `strain-gauge` | `gaugeFactor`, `strain` |
| `stretch-resistance` | `stretch` |
| `thermal-shock` | `modulus`, `expansion`, `strength`, `jump` |
| `tractive-force` | `efficiency`, `ratio` |
| `transformer-efficiency` | `ironLoss`, `copperLoss`, `load` |
| `tunnel-current` | `decay`, `gap` |
| `turbine` | `inPressure`, `inTemperature`, `outPressure`, `outTemperature` |
| `ventilation-flow` | *not chosen yet* |
| `venturi-flow` | `dischargeCoefficient`, `beta`, `pressureDifference` |
| `vortex-shedding` | `strouhal`, `diameter` |
| `voyage-fuel` | `coefficient`, `speed` |
| `water` | *not chosen yet* |
| `wave-speed` | *not chosen yet* |
| `weibull-survival` | `referenceVolume`, `referenceStress`, `volume`, `stress` |
| `wet-steam` | *not chosen yet* |
| `wet-turbine` | `inPressure`, `inTemperature`, `outTemperature` |
| `wetland-outflow` | `rate`, `inflow` |
| `wood-shrinkage` | `totalShrinkage`, `fibreSaturation` |
| `yield-balance` | `yield` |

## `law` (112)

The arithmetic of a closed formula, with its assumptions in the documentation.

`adc-resolution`, `amplifier`, `ballast-capacity`, `beam`, `betz-limit`, `bill`, `box-gap`, `box-stack`, `bragg`, `break-even`, `build-time`, `cable`, `cables`, `cantilever-frequency`, `capture-intensity`, `carbon-abatement`, `carbon-nitrogen`, `carrier-density`, `chute-slide`, `clock-bias`, `composite-modulus`, `confinement-energy`, `contour`, `conveyor`, `cost-index`, `coulomb-blockade`, `crash-pulse`, `deadweight`, `diffusion-time`, `dive-depth`, `divider`, `dose-accumulation`, `downstream-recovery`, `draught`, `drying-water`, `earned-value`, `eirp-limit`, `elastic-strain`, `end-of-life`, `endowment-spending`, `energy-payback`, `engine-efficiency`, `equipment-effectiveness`, `escape-speed`, `far-field`, `fit`, `floating`, `forward-rate`, `frame`, `froude-model`, `fuel-co2`, `gate-budget`, `gauge-temperature`, `ground-sample`, `horizon-range`, `hover-cushion`, `hull-girder`, `instrument-lag`, `joint-group`, `landauer`, `laplace-pressure`, `lapse-stability`, `levelling-loop`, `light-tie`, `line-loss`, `lithography-resolution`, `load-power`, `loan`, `loop-load`, `map-area`, `mass-sensor`, `mercator-scale`, `microchannel-flow`, `muscle-force`, `orbit-period`, `orbit-transfer`, `order-cost`, `particle-diffusion`, `passage-time`, `photo-overlap`, `plate-capacitor`, `poiseuille-flow`, `radio-link`, `radioactive-decay`, `real-rate`, `recycling`, `recycling-cap`, `risk-reserve`, `rocket-delta-v`, `rocket-thrust`, `rollover-threshold`, `savings-goal`, `scaffold`, `shaft-strength`, `similitude`, `slope-reduction`, `specific-surface`, `speedometer-error`, `stagnation-temperature`, `step-response`, `stiff-tie-mass`, `stream-mix`, `sustainable-harvest`, `switching-power`, `torsion-box`, `treatment-train`, `trim-change`, `true-airspeed`, `turn-radius`, `ultrasound-echo`, `wash-stages`, `wheatstone-bridge`

## `compliance` (24)

A case meets a cited rule; the rule is data.

`air-quality`, `bolts`, `capital-ratio`, `concrete-section`, `core-cooling`, `derating`, `design-code`, `drinking-water`, `egress-width`, `footing`, `hazard`, `joists`, `lifts`, `main-circuit`, `nasa-credibility`, `noise-dose`, `nuclear-steel`, `operating-range`, `pcmm`, `rc-interaction`, `risk-informed-credibility`, `storeys`, `vessel`, `worker-dose`

## `proof` (204)

A mathematical fact about the data; there is no model to validate.

`ac-grid`, `ac-power-flow`, `activation-times`, `aloha-throughput`, `amdahl-speedup`, `area-metric`, `assembly`, `assurance-case`, `availability`, `bar-error`, `bond-price`, `brick-error`, `buckling`, `budget`, `calibration-chain`, `calibration-line`, `capacity`, `capacity-design`, `cardiac-bath-convergence`, `cardiac-ep-convergence`, `cash-flow`, `cfg-ambiguous`, `cfg-ll1`, `cfg-lr1`, `cfg-useful`, `circuit`, `circuit-topology`, `clash`, `cnc-program`, `cohort-convergence`, `combinations`, `compound-return`, `conformal-alarm`, `conformal-risk-control`, `conformal-shift-monitor`, `controllability`, `critical-speeds`, `ctlti-bounded-real`, `ctlti-h2`, `ctlti-invariant-ellipsoid`, `ctlti-lyapunov`, `ctlti-passivity`, `ctlti-popov`, `ctlti-sector`, `dc-power-flow`, `dimension-chain`, `dlti-bounded-real`, `dlti-contraction`, `dlti-dwell-time`, `dlti-dwell-time-disturbance`, `dlti-h2`, `dlti-invariant-ellipsoid`, `dlti-lqr`, `dlti-lyapunov`, `dlti-passivity`, `dlti-sector`, `dlti-small-gain`, `dlti-switched-invariant-ellipsoid`, `dlti-switched-lyapunov`, `drift`, `dt-sos-lyapunov`, `elastic-brick-error`, `elastic-tri-error`, `equations`, `erlang`, `error-accumulation`, `error-rate-bound`, `evacuation`, `expected-loss`, `explicit-step`, `failure-probability-bound`, `failure-rate-bound`, `failure-tolerance`, `fault-spread`, `fault-tree`, `feature-control`, `feedback-linearization`, `fixed-point-controller`, `float-error-bound`, `flow-network-balance`, `fmea`, `forced-vibration`, `formula-cases`, `frame-capacity-design`, `frame-collapse`, `frame-ductile`, `frame-removal`, `frequency-bands`, `frequency-response`, `friction-contact`, `grid-cascade`, `grid-convergence`, `guccione-stress`, `guccione-uniaxial`, `heart-rate-range`, `insurance-pool`, `integer-cases`, `integer-ranges`, `k-eff-bounds`, `laminate`, `linear-system`, `link-window`, `linkage`, `linkage-forces`, `logic`, `logic-arithmetic`, `logic-equivalence`, `logic-levels`, `logic-property`, `logic-schematic`, `lp-optimal`, `machines`, `manufactured-solution`, `mealy-equivalence`, `measurement-uncertainty`, `mesh-quality`, `mix-ups`, `modal-combination`, `mode-frequencies`, `mode-residuals`, `model-references`, `mold-part`, `motion-profile`, `net-graph-bounds`, `net-graph-deployed`, `net-graph-float-bounds`, `net-graph-proof`, `net-graph-slopes`, `neural-loop`, `niederer-benchmark`, `normalized-equation`, `nyquist-rate`, `onnx-vnnlib-proof`, `order-of-accuracy`, `paired-comparison`, `parcel-area`, `pi-groups`, `pid`, `pipe-network`, `plastic-collapse`, `plate-error`, `polygon-section`, `portfolio-risk`, `potential-network`, `print-program`, `quantise-error`, `quantized-graph-proof`, `quantized-net-bounds`, `quantized-net-gap`, `queue`, `queue-delay`, `ramp`, `relu-bounds`, `relu-deployed`, `relu-equivalence`, `relu-float-bounds`, `relu-float-gap`, `relu-proof`, `repetition-code`, `requirements`, `response-time-jitter`, `risk`, `robust`, `root`, `route`, `sampling`, `schedule`, `servo-tracking`, `shakedown`, `single-points`, `sliding-mode`, `smoothing-radius`, `sos-lyapunov`, `sos-region`, `space-frame`, `spanner-swing`, `spares`, `sparse-model`, `sparse-system`, `state-machine`, `static-equilibrium`, `storage`, `stress-field`, `tolerance`, `tool-room`, `tools`, `trade-off`, `trajectory`, `traverse`, `tree-ensemble-proof`, `tri-error`, `trilateration`, `truss-certificate`, `truss-design`, `truss-stability`, `uncertainty-budget`, `unit-consistency`, `upwind-courant`, `validation-comparison`, `variety-reduction`, `vibration-decay`, `vibration-frequency`, `vnnlib-proof`, `weight-balance`
