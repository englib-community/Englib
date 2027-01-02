# What each kind validates

Generated from `docs/validation.json` by `scripts/validation.py`; do not edit.

A certificate proves a claim about a model. For some kinds the model is only arithmetic (a formula applied to numbers), for others it rests on numbers that someone measured. The first is exact; the second holds **only where the measurements were made**. This page says which is which.

| Class | Kinds | Meaning |
|---|---|---|
| `validated` | 16 | has its own tests and range of validity, and refuses use outside it |
| `empirical` | 111 | uses measured or fitted numbers; `range` says which ones a `validity` block must cover |
| `law` | 131 | the arithmetic of a closed formula, with its assumptions in the documentation |
| `compliance` | 24 | a case meets a cited rule; the rule is data |
| `proof` | 234 | a mathematical fact about the data; there is no model to validate |

## Range of validity for measured numbers

111 of the 111 empirical kinds can carry a `validity` block, and the checker then refuses a certificate whose measured numbers lie outside the tests. Example (a car on a wet road; the friction was measured at speeds from 8 to 25 m/s and decelerations from 4 to 6 m/s²):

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
* A field may be a list (the coefficients of the surfaces of a site): every number of it must lie in the span of the tests. A kind may also need a **condition** that the certificate does not contain, such as the temperature of an equilibrium constant: the block states it in `conditions`, and it is checked in the same way.
* A certificate of such a kind without a `validity` block is still accepted, and the checker reports `"validity": "none"`; with `--require-range` it is refused.
* The range is a box, one field at a time (`Core.Validity`): an unusual combination of usual values is not detected. What the tests measured, and whether they were done well, is evidence that stays with the person who made them.

## `validated` (16)

Has its own tests and range of validity, and refuses use outside it.

`conformal-coverage`, `conformal-groups`, `containment`, `covering-array`, `design-of-experiments`, `fatigue`, `fatigue-history`, `few-tests-validation`, `heat-exchanger`, `k-eff-validation`, `optimal-design`, `pipe-loss`, `pump`, `steam-generator`, `testability`, `water`

## `empirical` (111)

Uses measured or fitted numbers; `range` says which ones a `validity` block must cover.

| Kind | Fields that the `validity` block must cover |
|---|---|
| `aeration` | `kla`, `saturation`, `uptake` |
| `ald` | `growth` |
| `battery-pack` | `current` |
| `bearing` | `rating` |
| `binding-fraction` | `kd`, `concentration` |
| `biogas` | `methaneYield`, `heatingValue` |
| `bioprint-shear` | `viscosity`, `flow` |
| `boiler` | `feedPressure`, `feedTemperature`, `steamPressure`, `steamTemperature` |
| `bone-strain` | `modulus`, `stress` |
| `box-model` | `wind`, `mixingHeight` |
| `brake-power` | `hull`, `openWater`, `rotative`, `speed` |
| `braking` | `slowing`, `speed`, `reaction` |
| `breguet-range` | `liftToDrag`, `fuelConsumption`, `speed` |
| `cancer-risk` | `slopeFactor`, `concentration` |
| `casting-riser` | `factor` |
| `charge-time` | `efficiency`, `power` |
| `chemical-equilibrium` | `constant`; conditions `temperature` |
| `chemostat-biomass` | `muMax`, `halfSaturation`, `yield`, `dilution` |
| `chip-yield` | `density` |
| `column` | `volatility` |
| `column-capacity` | `capacity` |
| `cornering` | `grip`, `speed` |
| `crack` | `shape`, `toughness`, `stress` |
| `crack-growth` | `toughness` |
| `creep-strain` | `modulus`, `timeConstant`, `stress`, `time` |
| `crew-duration` | `productivity` |
| `crystal-size` | `shapeFactor` |
| `curvature-correction` | `refraction` |
| `cutoff-grade` | `recovery`, `price` |
| `dc-motor-speed` | `constant`, `torque` |
| `detection-limit` | `sigma`, `slope`, `concentration` |
| `diafiltration` | `sieving` |
| `dosing` | `dose`, `keepLow`, `keepHigh` |
| `drag-power` | `dragCoefficient`, `speed` |
| `drawbar-power` | `efficiency`, `speed` |
| `dry-slope` | `friction`, `depth`, `gradient` |
| `eclipse-battery` | `efficiency`, `depth` |
| `electrowinning-mass` | `efficiency`, `current` |
| `enzyme-activity` | `rate`, `time` |
| `enzyme-rate` | `vmax`, `km`, `substrate` |
| `ev-range` | `rolling`, `drag`, `speed` |
| `fibre` | `attenuation`, `length` |
| `field-capacity` | `efficiency`, `speed` |
| `film-thickness` | `rate`, `time` |
| `flame-temperature` | `airRatio`, `inletTemperature` |
| `flash` | `k`; conditions `temperature` |
| `following` | `leaderBraking`, `followerBraking`, `reaction`, `speed` |
| `fuel-range` | `consumption`, `speed` |
| `gas-heating` | `t1`, `t2`, `p1`, `p2` |
| `glide-reach` | `glideRatio` |
| `grade` | `rolling`, `grade` |
| `hall-petch` | `friction`, `coefficient`, `grain` |
| `heat-loss` | `cold`, `dew` |
| `hot-water` | `efficiency` |
| `hydro-power` | `efficiency`, `lossCoefficient`, `flow`, `grossHead` |
| `irrigation` | `kc`, `et0`, `efficiency` |
| `lagoon-outflow` | `rate`, `detention` |
| `lake-balance` | `decay` |
| `langmuir-uptake` | `capacity`, `affinity`, `concentration` |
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
| `reverberation` | `coefficient` |
| `reverse-osmosis` | `permeability`, `pressure`, `concentration`, `temperature` |
| `road-power` | `rolling`, `drag`, `speed` |
| `rtd-temperature` | `coefficient`, `resistance` |
| `runoff` | `coefficient` |
| `settling-capture` | `diameter`, `viscosity`, `flowSpeed` |
| `silo-pressure` | `friction`, `depth` |
| `solar-efficiency` | `irradiance` |
| `solar-gain` | `shading`, `transmittance`, `irradiance` |
| `space-charge` | `voltage`, `thickness`, `mobility` |
| `spring` | `modulus`, `correction`, `allowed` |
| `stall` | `liftCoefficient`, `density`, `speed` |
| `stimulus-current` | `rheobase`, `chronaxie`, `width` |
| `strain-gauge` | `gaugeFactor`, `strain` |
| `stretch-resistance` | `stretch` |
| `thermal-shock` | `modulus`, `expansion`, `strength`, `jump` |
| `tractive-force` | `efficiency`, `ratio` |
| `transformer-efficiency` | `ironLoss`, `copperLoss`, `load` |
| `tunnel-current` | `decay`, `gap` |
| `turbine` | `inPressure`, `inTemperature`, `outPressure`, `outTemperature` |
| `venturi-flow` | `dischargeCoefficient`, `beta`, `pressureDifference` |
| `vortex-shedding` | `strouhal`, `diameter` |
| `voyage-fuel` | `coefficient`, `speed` |
| `weibull-survival` | `referenceVolume`, `referenceStress`, `volume`, `stress` |
| `wet-turbine` | `inPressure`, `inTemperature`, `outTemperature` |
| `wetland-outflow` | `rate`, `inflow` |
| `wood-shrinkage` | `totalShrinkage`, `fibreSaturation` |
| `yield-balance` | `yield` |

## `law` (131)

The arithmetic of a closed formula, with its assumptions in the documentation.

`adc-resolution`, `amplifier`, `ballast-capacity`, `beam`, `betz-limit`, `bill`, `biofilter-load`, `box-gap`, `box-stack`, `bragg`, `break-even`, `build-time`, `cable`, `cables`, `cantilever-frequency`, `capture-intensity`, `carbon-abatement`, `carbon-nitrogen`, `cardiac-output`, `carrier-density`, `chute-slide`, `clock-bias`, `combustion-air`, `composite-modulus`, `compost`, `confinement-energy`, `contour`, `conveyor`, `cost-index`, `coulomb-blockade`, `crash-pulse`, `deadweight`, `diffusion-time`, `dive-depth`, `divider`, `dose-accumulation`, `downstream-recovery`, `draught`, `drug-loading`, `drying-water`, `dye-dilution`, `earned-value`, `eirp-limit`, `elastic-strain`, `end-of-life`, `endowment-spending`, `energy-payback`, `engine-efficiency`, `equipment-effectiveness`, `escape-speed`, `far-field`, `fermenter-productivity`, `fit`, `floating`, `forward-rate`, `frame`, `froude-model`, `fuel-co2`, `gate-budget`, `gauge-temperature`, `ground-sample`, `horizon-range`, `hover-cushion`, `hull-girder`, `implant-share`, `infusion-dose`, `instrument-lag`, `joint-group`, `landauer`, `landfill-life`, `laplace-pressure`, `lapse-stability`, `lattice-match`, `levelling-loop`, `light-tie`, `line-loss`, `lithography-resolution`, `load-power`, `loan`, `loop-load`, `map-area`, `mass-sensor`, `mercator-scale`, `microchannel-flow`, `muscle-force`, `orbit-period`, `orbit-transfer`, `order-cost`, `particle-diffusion`, `passage-time`, `photo-overlap`, `plate-capacitor`, `poiseuille-flow`, `radio-link`, `radioactive-decay`, `real-rate`, `recycling`, `recycling-cap`, `risk-reserve`, `rocket-delta-v`, `rocket-thrust`, `rollover-threshold`, `savings-goal`, `scaffold`, `screening-hits`, `shaft-strength`, `similitude`, `slope-reduction`, `sludge-age`, `specific-surface`, `speedometer-error`, `sprayer`, `stagnation-temperature`, `step-response`, `sterile-release`, `sterilization`, `stiff-tie-mass`, `stream-mix`, `sustainable-harvest`, `switching-power`, `torsion-box`, `treatment-train`, `trim-change`, `true-airspeed`, `turn-radius`, `ultrasound-echo`, `ventilation-flow`, `wash-stages`, `wave-speed`, `wet-steam`, `wheatstone-bridge`

## `compliance` (24)

A case meets a cited rule; the rule is data.

`air-quality`, `bolts`, `capital-ratio`, `concrete-section`, `core-cooling`, `derating`, `design-code`, `drinking-water`, `egress-width`, `footing`, `hazard`, `joists`, `lifts`, `main-circuit`, `nasa-credibility`, `noise-dose`, `nuclear-steel`, `operating-range`, `pcmm`, `rc-interaction`, `risk-informed-credibility`, `storeys`, `vessel`, `worker-dose`

## `proof` (234)

A mathematical fact about the data; there is no model to validate.

`ac-grid`, `ac-power-flow`, `activation-times`, `aloha-throughput`, `amdahl-speedup`, `area-metric`, `assembly`, `assurance-case`, `availability`, `bar-error`, `barrier`, `bond-price`, `brick-error`, `buckling`, `budget`, `calibration-chain`, `calibration-line`, `capacity`, `capacity-design`, `cardiac-bath-convergence`, `cardiac-ep-convergence`, `cash-flow`, `cfg-ambiguous`, `cfg-ll1`, `cfg-lr1`, `cfg-useful`, `circuit`, `circuit-topology`, `clash`, `cnc-program`, `cohort-convergence`, `combinations`, `compound-return`, `cone-program`, `conformal-alarm`, `conformal-risk-control`, `conformal-shift-monitor`, `controllability`, `critical-speeds`, `ctlti-bounded-real`, `ctlti-h2`, `ctlti-invariant-ellipsoid`, `ctlti-lyapunov`, `ctlti-passivity`, `ctlti-popov`, `ctlti-sector`, `dc-power-flow`, `demand-failure-probability`, `dimension-chain`, `distance-network`, `dlti-bounded-real`, `dlti-contraction`, `dlti-dwell-time`, `dlti-dwell-time-disturbance`, `dlti-h2`, `dlti-invariant-ellipsoid`, `dlti-lqr`, `dlti-lyapunov`, `dlti-passivity`, `dlti-sector`, `dlti-small-gain`, `dlti-switched-invariant-ellipsoid`, `dlti-switched-lyapunov`, `drift`, `dt-sos-lyapunov`, `elastic-brick-error`, `elastic-tet-error`, `elastic-tri-error`, `equations`, `erlang`, `error-accumulation`, `error-rate-bound`, `evacuation`, `exceedance-probability`, `expected-loss`, `explicit-step`, `failure-probability-bound`, `failure-rate-bound`, `failure-tolerance`, `fault-spread`, `fault-tree`, `feature-control`, `feedback-linearization`, `fixed-point-controller`, `float-error-bound`, `flow-network-balance`, `fmea`, `forced-vibration`, `formula-cases`, `frame-capacity-design`, `frame-collapse`, `frame-ductile`, `frame-removal`, `frequency-bands`, `frequency-response`, `friction-contact`, `grid-cascade`, `grid-convergence`, `guccione-stress`, `guccione-uniaxial`, `heart-rate-range`, `helmert-fit`, `hypothesis-test`, `insurance-pool`, `integer-cases`, `integer-ranges`, `k-eff-bounds`, `laminate`, `least-squares`, `linear-range`, `linear-system`, `link-window`, `linkage`, `linkage-forces`, `logic`, `logic-arithmetic`, `logic-equivalence`, `logic-levels`, `logic-property`, `logic-schematic`, `lp-optimal`, `machines`, `manufactured-solution`, `mcdc-coverage`, `mealy-equivalence`, `measurement-uncertainty`, `mesh-quality`, `minimal-conflict`, `mix-ups`, `modal-combination`, `mode-frequencies`, `mode-residuals`, `model-references`, `mold-part`, `motion-profile`, `net-graph-bounds`, `net-graph-deployed`, `net-graph-float-bounds`, `net-graph-proof`, `net-graph-slopes`, `neural-loop`, `niederer-benchmark`, `nonlinear-tet-error`, `nonlinear-tri-error`, `normalized-equation`, `nyquist-rate`, `onnx-vnnlib-proof`, `order-of-accuracy`, `paired-comparison`, `parcel-area`, `pi-groups`, `pid`, `pipe-network`, `plane-collapse`, `plastic-collapse`, `plate-error`, `polygon-section`, `portfolio-risk`, `potential-network`, `prediction`, `print-program`, `quantise-error`, `quantized-graph-proof`, `quantized-net-bounds`, `quantized-net-gap`, `queue`, `queue-delay`, `ramp`, `relu-bounds`, `relu-deployed`, `relu-equivalence`, `relu-float-bounds`, `relu-float-gap`, `relu-proof`, `repetition-code`, `requirements`, `response-time-jitter`, `risk`, `robot-clearance`, `robot-inertia`, `robot-pose`, `robot-separation`, `robot-speed`, `robot-torque`, `robust`, `root`, `route`, `sample-mean-bound`, `sampling`, `schedule`, `servo-tracking`, `shakedown`, `signal-requirement`, `single-points`, `sliding-mode`, `smoothing-radius`, `sobol-indices`, `sos-lyapunov`, `sos-region`, `space-frame`, `spanner-swing`, `spares`, `sparse-model`, `sparse-system`, `state-machine`, `static-equilibrium`, `storage`, `stress-field`, `tet-error`, `tet-heat-error`, `tolerance`, `tool-room`, `tools`, `trace-matrix`, `trade-off`, `training-step`, `trajectory`, `traverse`, `tree-ensemble-proof`, `tri-error`, `trilateration`, `truss-certificate`, `truss-design`, `truss-stability`, `uncertainty-budget`, `unit-consistency`, `upwind-courant`, `validation-comparison`, `variety-reduction`, `vibration-decay`, `vibration-frequency`, `vipr`, `vnnlib-proof`, `weight-balance`
