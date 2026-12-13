/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.StallSpeed
public import Englib.Cert.Aerospace.ThinWall
public import Englib.Cert.Aerospace.WeightBalance
public import Englib.Cert.Automotive.Braking
public import Englib.Cert.Automotive.Following
public import Englib.Cert.Automotive.Grade
public import Englib.Cert.Biomedical.Dosing
public import Englib.Cert.Biomedical.Ramp
public import Englib.Cert.Biomedical.ScaffoldOxygen
public import Englib.Cert.Building.Clash
public import Englib.Cert.Building.HeatLoss
public import Englib.Cert.Building.Quantities
public import Englib.Cert.Building.Reverberation
public import Englib.Cert.Chemical.Distillation
public import Englib.Cert.Chemical.Equilibrium
public import Englib.Cert.Chemical.Flash
public import Englib.Cert.Civil.Beam.Design
public import Englib.Cert.Civil.Cable.Cable
public import Englib.Cert.Civil.Concrete.Interaction
public import Englib.Cert.Civil.Concrete.Section
public import Englib.Cert.Civil.Frame.Equilibrium
public import Englib.Cert.Civil.Frame.Space
public import Englib.Cert.Civil.Geotech.EarthPressure
public import Englib.Cert.Civil.Geotech.Footing
public import Englib.Cert.Civil.Hydraulic.PipeNetwork
public import Englib.Cert.Civil.Seismic.Storeys
public import Englib.Cert.Civil.Timber.Joist
public import Englib.Cert.Civil.Truss.Design
public import Englib.Cert.Civil.Truss.Stability
public import Englib.Cert.Communications.ErlangB
public import Englib.Cert.Communications.FibreLink
public import Englib.Cert.Communications.Routing
public import Englib.Cert.Control.Drift
public import Englib.Cert.Control.FeedbackLinearization
public import Englib.Cert.Control.SlidingMode
public import Englib.Cert.Control.MotionProfile
public import Englib.Cert.Control.PID
public import Englib.Cert.Core.Buckling
public import Englib.Cert.Core.BucklingModes
public import Englib.Cert.Core.Combinations
public import Englib.Cert.Core.Dynamics.Lyapunov
public import Englib.Cert.Core.Dynamics.Lyapunov.SOS
public import Englib.Cert.Core.Dynamics.Lyapunov.SOSDiscrete
public import Englib.Cert.Core.Dynamics.Lyapunov.DwellTime
public import Englib.Cert.Control.HInfinity
public import Englib.Cert.Control.HInfinity.Continuous
public import Englib.Cert.Control.HTwo
public import Englib.Cert.Control.LQR
public import Englib.Cert.Control.Servo
public import Englib.Cert.Control.SmallGain
public import Englib.Cert.Control.Passivity
public import Englib.Cert.Control.InvariantEllipsoid
public import Englib.Cert.Control.InvariantEllipsoid.DwellTime
public import Englib.Cert.Control.Sector
public import Englib.Cert.Control.Sector.Continuous
public import Englib.Cert.Control.Sector.Popov
public import Englib.Cert.Core.LinearProgram
public import Englib.Cert.Core.LinearSystem
public import Englib.Cert.Core.SparseSystem
public import Englib.Cert.Core.PlasticCollapse
public import Englib.Cert.Core.FormulaCases
public import Englib.Cert.Core.ModalCombination
public import Englib.Cert.Core.PolygonSection
public import Englib.Cert.Core.PotentialNetwork
public import Englib.Cert.Core.Robust
public import Englib.Cert.Core.Root
public import Englib.Cert.Core.Equations
public import Englib.Cert.Core.Modes
public import Englib.Cert.Core.BarError
public import Englib.Cert.Core.DesignCode
public import Englib.Cert.Core.FaultTree
public import Englib.Cert.Core.ModeFrequencies
public import Englib.Cert.Core.PlateError
public import Englib.Cert.Core.BrickError
public import Englib.Cert.Core.TriError
public import Englib.Cert.Fields
public import Englib.Cert.Sha256
public import Englib.Cert.Core.Trajectory
public import Englib.Cert.Core.SteamBalance
public import Englib.Cert.Core.Uncertainty
public import Englib.Cert.Core.Water
public import Englib.Cert.Core.WetSteam
public import Englib.Cert.Electrical.Cable.VoltageDrop
public import Englib.Cert.Electrical.Circuits.Network
public import Englib.Cert.Electrical.Power.ACGrid
public import Englib.Cert.Electrical.Power.DCPowerFlow
public import Englib.Cert.Electrical.Power.Photovoltaic
public import Englib.Cert.Electrical.Power.Storage
public import Englib.Cert.Electronics.LogicLevels
public import Englib.Cert.Electronics.Amplifier
public import Englib.Cert.Electronics.Divider
public import Englib.Cert.Electronics.Logic
public import Englib.Cert.Environmental.HazardQuotient
public import Englib.Cert.Environmental.Recycling
public import Englib.Cert.Environmental.Runoff
public import Englib.Cert.EnvironmentalBiotech.Biogas
public import Englib.Cert.EnvironmentalBiotech.Bioremediation
public import Englib.Cert.EnvironmentalBiotech.Compost
public import Englib.Cert.Finance.BreakEven
public import Englib.Cert.Finance.CashFlow
public import Englib.Cert.Finance.Loan
public import Englib.Cert.FluidThermal.Fluid.Pump
public import Englib.Cert.FluidThermal.Fluid.Turbulent
public import Englib.Cert.FluidThermal.Heat.HeatExchanger
public import Englib.Cert.Geomatic.Contour
public import Englib.Cert.Geomatic.Shoelace
public import Englib.Cert.Geomatic.Traverse
public import Englib.Cert.IndustrialBiotech.Aeration
public import Englib.Cert.IndustrialBiotech.PCR
public import Englib.Cert.IndustrialBiotech.Sterilization
public import Englib.Cert.Manufacturing.Quality
public import Englib.Cert.Manufacturing.Queue
public import Englib.Cert.Manufacturing.DimensionChain
public import Englib.Cert.Electrical.Power.CircuitTopology
public import Englib.Cert.Core.FlowBalance
public import Englib.Cert.Electronics.Netlist
public import Englib.Cert.Building.ModelReferences
public import Englib.Cert.Manufacturing.FeatureControl
public import Englib.Cert.Electronics.Arithmetic
public import Englib.Cert.Electronics.Equivalence
public import Englib.Cert.Electronics.Property
public import Englib.Cert.Manufacturing.Schedule
public import Englib.Cert.Maritime.Deadweight
public import Englib.Cert.Maritime.Floating
public import Englib.Cert.Maritime.FreshWater
public import Englib.Cert.Materials.Fatigue
public import Englib.Cert.Materials.Fracture
public import Englib.Cert.Materials.ThermalShock
public import Englib.Cert.Mechanical.Machine.Fits
public import Englib.Cert.Mechanical.Machine.Tools
public import Englib.Cert.Mechanical.Machine.Bolts
public import Englib.Cert.Mechanical.Machine.Bearing
public import Englib.Cert.Mechanical.Machine.Group
public import Englib.Cert.Mechanical.Machine.Spring
public import Englib.Cert.Mechanical.Pressure.ThinVessel
public import Englib.Cert.Mechanical.Statics.Equilibrium
public import Englib.Cert.Mechanical.Vibration.Decay
public import Englib.Cert.Mechanical.Vibration.Forced
public import Englib.Cert.Mechanical.Vibration.Frequency
public import Englib.Cert.Nanotechnology.AtomicLayer
public import Englib.Cert.Nanotechnology.Bragg
public import Englib.Cert.Nanotechnology.Landauer
public import Englib.Cert.OtherEngineering.Conveyor
public import Englib.Cert.OtherEngineering.Irrigation
public import Englib.Cert.OtherEngineering.Sprayer
public import Englib.Cert.Practice.Budget
public import Englib.Cert.Practice.Contingency
public import Englib.Cert.Practice.UncertaintyBudget
public import Englib.Cert.Practice.Spares
public import Englib.Cert.Practice.Availability
public import Englib.Cert.Practice.Assembly
public import Englib.Cert.Practice.ToolRoom
public import Englib.Cert.Practice.SpannerSwing
public import Englib.Cert.Core.Dynamics.Controllability
public import Englib.Cert.Practice.CalibrationChain
public import Englib.Cert.Practice.SinglePoints
public import Englib.Cert.Practice.TradeOff
public import Englib.Cert.Practice.MixUps
public import Englib.Cert.Manufacturing.Capability
public import Englib.Cert.Civil.Construction.Lifts
public import Englib.Cert.Practice.EndOfLife
public import Englib.Cert.Practice.Testability
public import Englib.Cert.Practice.FaultSpread
public import Englib.Cert.Practice.OperatingRange
public import Englib.Cert.Practice.Derating
public import Englib.Cert.Practice.FMEA
public import Englib.Cert.Practice.Requirements
public import Englib.Cert.Practice.Margin
public import Englib.Cert.Practice.Risk
public import Englib.Cert.Resources.Nuclear.Decay
public import Englib.Cert.Resources.Nuclear.Containment
public import Englib.Cert.Resources.Nuclear.CoreCooling
public import Englib.Cert.Resources.Nuclear.KEff
public import Englib.Cert.Resources.Nuclear.PressureEquipment
public import Englib.Cert.Resources.Nuclear.SteamGenerator
public import Englib.Cert.Resources.Nuclear.Validation
public import Englib.Cert.Resources.Nuclear.WorkerDose

/-!
# `englib-check`: command-line certificate checker

Run through the wrapper (no native build of Mathlib required):

```
scripts/englib-check [--json] CERT.json [CERT.json ...]
```

The `kind` field selects the certificate kind:
`truss-equilibrium` (the default when `kind` is absent), `truss-design`
(equilibrium plus member strength and buckling, see
`Englib/Cert/Civil/Truss/Design.lean`), `truss-stability`
(see `Englib/Cert/Civil/Truss/Stability.lean`), `dlti-lyapunov`,
`dlti-switched-lyapunov` and `ctlti-lyapunov` (see
`Englib/Cert/Core/Dynamics/Lyapunov.lean`), `sos-lyapunov` and `sos-region` (see
`Englib/Cert/Core/Dynamics/Lyapunov/SOS.lean`), `dt-sos-lyapunov` (see
`Englib/Cert/Core/Dynamics/Lyapunov/SOSDiscrete.lean`), `dlti-dwell-time` (see
`Englib/Cert/Core/Dynamics/Lyapunov/DwellTime.lean`), `dlti-bounded-real` and `ctlti-bounded-real`
(see `Englib/Cert/Control/HInfinity.lean` and `Englib/Cert/Control/HInfinity/`), `dlti-h2`
and `ctlti-h2` (see `Englib/Cert/Control/HTwo.lean`), `dlti-passivity` and `ctlti-passivity`
(see `Englib/Cert/Control/Passivity.lean`), `dlti-invariant-ellipsoid` and
`ctlti-invariant-ellipsoid` and `dlti-switched-invariant-ellipsoid` (see
`Englib/Cert/Control/InvariantEllipsoid.lean`), `dlti-dwell-time-disturbance` (see
`Englib/Cert/Control/InvariantEllipsoid/DwellTime.lean`), `dlti-sector`,
`ctlti-sector` and `ctlti-popov` (see `Englib/Cert/Control/Sector.lean` and
`Englib/Cert/Control/Sector/`), and
`pipe-network` (see `Englib/Cert/Civil/Hydraulic/`), `dc-power-flow` (see
`Englib/Cert/Electrical/Power/`), `vibration-frequency`, `forced-vibration`,
`vibration-decay`, `static-equilibrium`, `k-eff-bounds`,
`k-eff-validation`, `core-cooling`, `steam-generator`, `containment`,
`nuclear-steel`, `main-circuit`, `pump`, `pipe-loss`,
`drift`, `footing`, `heat-loss`, `flash`, `storage`, `tolerance`,
`concrete-section`, `schedule`, `floating`, `cable`, `storeys`, `logic`, `amplifier`, `queue`,
`sampling`, `dosing`, `ac-grid`, `spring`, `joint-group`, `pid`,
`chemical-equilibrium`, `column`, `braking`, `route`, `risk`, `bill`, `water`, `boiler`,
`turbine`, `wet-steam`, `wet-turbine`, `cables`, `pv-string`, `erlang`, `clash`,
`root`, `trajectory`, `equations`, `frequency-bands`, `bar-error`, `design-code`, `fault-tree`,
`mode-frequencies`, `plate-error`, `brick-error`, `tri-error`,
`buckling`,
`potential-network`,
`robust`,
`combinations`,
`linear-system`, `sparse-system`, `plastic-collapse`, `lp-optimal`,
`dimension-chain`, `circuit-topology`, `flow-network-balance`, `logic-schematic`,
`model-references`, `feature-control`, `logic-equivalence`, `logic-arithmetic`,
`logic-property`,
`sprayer`, `stall`, `sterilization`, `deadweight`, `grade`, `biogas`, `contour`, `break-even`,
`scaffold`, `thermal-shock`, `motion-profile`, `divider`, `recycling`, `risk-reserve`, `landauer`,
`traverse`, `runoff`, `compost`, `conveyor`, `torsion-box`, `pcr`, `bragg`,
`following`, `ramp`, `capacity`, `draught`, `loan`,
`weight-balance`, `hazard`, `parcel-area`, `ald`, `irrigation`, `aeration`, `remediation`,
`crack`, `bearing`,
`fibre`, `joists`, `reverberation`, `vessel`, `retaining-wall`,
`heat-exchanger` and `worker-dose` (see `Englib/Cert/Mechanical/`),
`fatigue` (see `Englib/Cert/Materials/`), `circuit` (see `Englib/Cert/Electrical/`),
`beam`, `frame` and `space-frame` (see `Englib/Cert/Civil/`), and `cash-flow` (see
`Englib/Cert/Finance/CashFlow.lean`).

Exit status: `0` all certificates verified, `1` at least one rejected,
`2` usage or I/O error.

With `--json`, one JSON object per certificate is printed per line:
`{"file": ..., "ok": true, "kind": ..., "nodes": n, "dim": d, "elements": m}`
(stability certificates add `"verdict"`: `"stable"`, `"determinate"` or
`"mechanism"`; Lyapunov certificates report `"verdict": "exponentially-stable"`,
`"states"` and `"rho"` (discrete time) or `"alpha"` (continuous time); designs report
`"verdict": "design-ok"`, `"nodes"`, `"elements"`, `"bucklingFactor"` and `"bucklingLaw"`; pipe
networks report `"verdict": "steady-state"`, `"nodes"`, `"pipes"`,
`"tolerance"` and `"supply"`; DC power flows report `"verdict": "secure"` or `"n-1-secure"`,
`"buses"`, `"lines"` and `"slackInjection"`; frequency certificates report
`"verdict": "frequency-bound"`, `"dofs"`, `"lambda"` and, with a trial vector,
`"upper"`; forced-vibration
certificates report `"verdict": "amplitude-ok"`, `"dofs"` and `"omega"`;
decay certificates report `"verdict": "decays"`, `"dofs"` and `"alpha"`;
equilibrium certificates report `"verdict": "balanced"`, `"wrenches"`,
`"forceTolerance"` and `"momentTolerance"`; multiplication factors
report `"verdict"` (`"subcritical"`, `"supercritical"` or `"k-bounded"`), `"unknowns"`,
`"lower"` and `"upper"`; validations report
`"verdict": "validated-subcritical"`, `"benchmarks"` and `"evidenceNeeded"`; core cooling reports
`"verdict": "within-limits"`, `"country"`, `"law"` and `"evidenceNeeded"`; worker doses report
`"verdict": "within-limits"`,
`"country"`, `"law"`, `"reading"`, `"months"` and `"evidenceNeeded"`; cash flows report
`"verdict"` (`"irr-bracketed"` or `"npv"`), `"npv"` at the discount rate,
`"irrBracket"` and `"conventional"`), or
`{"file": ..., "ok": false, "error": "..."}`.

With `--report`, each line also has `"sha256"` (the SHA-256 of the file's bytes), `"englib"`
(the version), `"commit"` (the value of the environment variable `ENGLIB_COMMIT`, which
`scripts/englib-check` sets from git, or `null`), `"lean"` (the Lean version), `"verifier"` (the
function that checked the certificate) and `"guarantee"` (the type it returned, whose proof
fields are the theorems the verdict rests on). A record built from this line ties a verdict to
one exact file and one exact version of the checker.

The guarantee: on `ok`, a `VerifiedTruss` / `VerifiedStability` value was
built, which contains a proof term of the claimed property for the parsed
data. This statement is about the *mathematical model* in the certificate;
see `DISCLAIMER.md` for what it does not mean.
-/

@[expose] public section

namespace Englib.Cert.Check

open Lean Englib.Cert

/-- `π` in floating point, used only to print frequencies, never in a check. -/
def piFloat : Float := 3.141592653589793

/-- The help text. -/
def usage : String :=
  "usage: englib-check [--json | --report] CERT.json [CERT.json ...]\n\n" ++
  "  --json:   one JSON line per certificate\n" ++
  "  --report: the same, plus the SHA-256 of the file, the Englib version and commit, and the\n" ++
  "            Lean function and type (its proofs) the verdict rests on\n\n" ++
  "Checks Englib truss certificates (exact rationals):\n" ++
  "  kind = truss-equilibrium (default): nodal equilibrium of a claimed solution\n" ++
  "  kind = truss-stability: right inverse of [A | E] (stable / determinate)\n" ++
  "                          or a mechanism mode (cannot carry every load)\n" ++
  "  kind = dlti-lyapunov:   Lyapunov certificate for x[k+1] = A x[k]\n" ++
  "                          (exponential stability with rate rho)\n" ++
  "  kind = sos-lyapunov: polynomial Lyapunov function for dx/dt = f(x), f polynomial\n" ++
  "                          (sums of squares): every state bounded, or decaying\n" ++
  "  kind = sos-region: the same inside a region V(x) < level (region of attraction)\n" ++
  "  kind = dt-sos-lyapunov: polynomial Lyapunov function for x[k+1] = f(x[k]),\n" ++
  "                          f polynomial: global, or inside V(x) <= level\n" ++
  "  kind = dlti-switched-lyapunov: one Lyapunov certificate for every mode of\n" ++
  "                          x[k+1] = A_s(k) x[k] (stable for every switching sequence)\n" ++
  "  kind = dlti-dwell-time: x[k+1] = A_s(k) x[k] decays whenever any two switches are at\n" ++
  "                          least dwell steps apart (one Lyapunov matrix per mode)\n" ++
  "  kind = dlti-dwell-time-disturbance: x[k+1] = A_s(k) x + B_s(k) w stays bounded when\n" ++
  "                          switches are at least dwell steps apart and |w|^2 <= mu\n" ++
  "  kind = dlti-bounded-real: energy gain (H-infinity) of x[k+1] = A x + B w, z = C x + D w\n" ++
  "                          is at most gamma (bounded-real lemma)\n" ++
  "  kind = ctlti-bounded-real: the same for dx/dt = A x + B w, z = C x + D w\n" ++
  "  kind = dlti-h2 / ctlti-h2: squared H2 norm (energy of the impulse responses, mean\n" ++
  "                          square output under unit white noise) is at most nu\n" ++
  "  kind = dlti-lqr: the state feedback u = F x costs at most x0' P x0 for the cost\n" ++
  "                          sum of x'Qx + u'Ru, and at most 1 + gap times the best\n" ++
  "  kind = servo-tracking: a servo keeps every limit on its error x - r (following error,\n" ++
  "                          command correction) at every step, for every planned motion r\n" ++
  "  kind = dlti-small-gain: two systems in a loop, each with a proved energy gain,\n" ++
  "                          gamma1 gamma2 < 1: the loop cannot build up energy\n" ++
  "  kind = feedback-linearization: the feedback u = alpha(x) + beta(x) v makes the\n" ++
  "                          polynomial system exactly linear in z = T(x): z' = A z + B v\n" ++
  "  kind = sliding-mode: a sliding-mode design reaches its boundary layer in time and keeps\n" ++
  "                          the tracking error within a bound, for every bounded load\n" ++
  "  kind = dlti-passivity / ctlti-passivity: the system cannot create energy (from rest,\n" ++
  "                          the energy put in, sum or integral of w . z, is never negative)\n" ++
  "  kind = dlti-invariant-ellipsoid / ctlti-invariant-ellipsoid: a state that starts in the\n" ++
  "                          ellipsoid x' P x <= 1 stays in it under bounded disturbances, and\n" ++
  "                          every named limit |h . x| <= b (commands, states) holds there\n" ++
  "  kind = dlti-switched-invariant-ellipsoid: the same for x[k+1] = A_s(k) x + B_s(k) w,\n" ++
  "                          whatever the mode at each step\n" ++
  "  kind = dlti-sector: x[k+1] = A x + B phi, y = C x, is stable for every nonlinearity\n" ++
  "                          phi in the sectors [a, b] (saturation, dead zone; circle crit.)\n" ++
  "  kind = ctlti-sector: the same in continuous time, dx/dt = A x + B phi(t)\n" ++
  "  kind = ctlti-popov: dx/dt = A x + B f(C x) is stable for every continuous, fixed\n" ++
  "                          nonlinearity f in the sectors [0, k] (Popov criterion)\n" ++
  "Exit status: 0 = all verified, 1 = some rejected, 2 = usage/IO error.\n\n" ++
  "A verified certificate means the stated model is mathematically consistent\n" ++
  "(first-order, pin-jointed, exact coordinates; exact linear model). " ++
  "It is NOT a statement that a real structure is safe. See DISCLAIMER.md."

/-- Kinds reported by a verdict, a message and the evidence still needed (1). -/
def simpleKindsA (kind contents : String) :
    Option (Except String (String × String × List String)) :=
  if kind == "route" then some <| do
    let V ← verifyRouteJson contents
    pure ("shortest-route",
      s!"  (length {Englib.Routing.Network.length V.route}; ",
      ["the links and their lengths"])
  else if kind == "end-of-life" then some <| do
    let V ← verifyEndOfLifeJson contents
    pure ("target-met", s!"  ({V.text}; ",
      ["each part's mass at the end of life", "each part really goes the way given (a \
        recycler takes it)", "which routes count, from whoever sets the target"])
  else if kind == "lifts" then some <| do
    let V ← verifyLiftsJson contents
    pure ("within-load-chart", s!"  ({V.text}; ",
      ["each crane's load chart, for its set-up (from the maker)", "each load, with hook block \
        and rigging", "each radius, at its largest during the lift"])
  else if kind == "machines" then some <| do
    let V ← verifyMachinesJson contents
    pure ("within-machine-limits", s!"  ({V.text}; ",
      ["each machine's limits (from its maker or the shop)", "each part's values"])
  else if kind == "mix-ups" then some <| do
    let V ← verifyMixUpsJson contents
    pure ("no-mix-ups", s!"  ({V.text}; ",
      ["each fit key really keeps other parts out", "the zones list every part within reach"])
  else if kind == "trade-off" then some <| do
    let V ← verifyTradeOffJson contents
    pure ("not-beaten", s!"  ({V.text}; ",
      ["each option's values", "no criterion that matters is left out"])
  else if kind == "single-points" then some <| do
    let V ← verifySinglePointsJson contents
    pure ("single-points-exact", s!"  ({V.text}; ",
      ["the list of parts and links is complete", "a failed part stops carrying; it does not \
        make new links"])
  else if kind == "calibration-chain" then some <| do
    let V ← verifyCalibrationChainJson contents
    pure ("chain-within-limits", s!"  ({V.text}; ",
      ["each step's uncertainty (from its calibration certificate)", "the steps are \
        independent", "no step of the chain is left out"])
  else if kind == "logic-levels" then some <| do
    let V ← verifyLogicLevelsJson contents
    pure ("levels-ok", s!"  ({V.text}; ",
      ["the levels from the datasheets, at the real load current", "every link is listed"])
  else if kind == "tool-room" then some <| do
    let V ← verifyToolRoomJson contents
    pure ("tool-room-ok", s!"  ({V.text}; ",
      ["the tool sizes (from the maker)", "every obstacle in the tool's height range is listed",
        "the bolts point the same way"])
  else if kind == "controllability" then some <| do
    let V ← verifyControllabilityJson contents
    pure ("controllability-ok", s!"  ({V.text}; ",
      ["the model (A, B, C) describes the real system", "time is in whole steps (discrete time)"])
  else if kind == "spanner-swing" then some <| do
    let V ← verifySpannerSwingJson contents
    pure ("spanner-swing-ok", s!"  ({V.text}; ",
      ["the spanner sizes (from the maker)", "every obstacle at the spanner's height is listed",
        "the bolts point the same way"])
  else if kind == "assembly" then some <| do
    let V ← verifyAssemblyJson contents
    pure ("assembly-order-ok", s!"  ({assemblyAdvice V}; ",
      ["every part and every part in the way of another is listed", "there is room to move \
        each part in and out", "tools and lifting are checked elsewhere"])
  else if kind == "tools" then some <| do
    let V ← verifyToolsJson contents
    pure ("toolkit-enough", s!"  ({toolsAdvice V}; ",
      ["every fastener is listed with its thread and head", "there is room to reach each \
        fastener with its tool"])
  else if kind == "availability" then some <| do
    let V ← verifyAvailabilityJson contents
    pure ("available-enough", s!"  ({availabilityAdvice V}; ",
      ["the MTBF and MTTR of each part (field data or datasheets)", "failures are independent \
        and switching to a copy always works", "every part the system needs is listed"])
  else if kind == "spares" then some <| do
    let V ← verifySparesJson contents
    pure ("spares-enough", s!"  ({sparesAdvice V}; ",
      ["the failure rates (field data or datasheets)", "failures are random, at a steady rate, \
        and independent", "no refill during the period"])
  else if kind == "fit" then some <| do
    let V ← verifyFitJson contents
    pure ("fit-within-limits", s!"  ({fitAdvice V}; ",
      ["the clearance the design needs", "the parts are made within their tolerances",
        "temperature and wear are allowed for in the clearance needed"])
  else if kind == "radioactive-decay" then some <| do
    let V ← verifyRadioDecayJson contents
    pure ("decayed-below-limit", s!"  ({V.text}; ",
      ["the amounts at the start (measured or computed)", "the half-lives",
        "no substance is made by the decay of another"])
  else if kind == "uncertainty-budget" then some <| do
    let V ← verifyUncertaintyBudgetJson contents
    pure ("uncertainty-within-limit", s!"  ({uncertaintyAdvice V}; ",
      ["every source of uncertainty is listed", "the sources are independent",
        "each standard uncertainty is right (calibration certificates, resolution, ...)"])
  else if kind == "bolts" then some <| do
    let V ← verifyBoltsJson contents
    pure ("bolts-hold", s!"  ({boltsAdvice V}; ",
      ["the bolts bought match their catalog size and class", "tension only, shared equally",
        "the safety factor from the rule followed"])
  else if kind == "testability" then some <| do
    let V ← verifyTestabilityJson contents
    let nTests := ((Json.parse contents).toOption.bind fun j =>
      (j.getObjValAs? (Array Json) "tests").toOption).map (·.size) |>.getD 0
    pure ("every-fault-seen", s!"  ({testabilityAdvice V nTests}; ",
      ["each test sees the faults listed for it (for example, shown by injecting each fault)"])
  else if kind == "fault-spread" then some <| do
    let V ← verifyFaultSpreadJson contents
    pure ("faults-contained", s!"  ({V.n} parts; a fault can reach {V.counts.1} of them; it \
      reaches no hazard ({V.counts.2} listed); ",
      ["every way a fault can spread is drawn as an arrow", "each barrier stops faults as drawn"])
  else if kind == "operating-range" then some <| do
    let V ← verifyOperatingRangeJson contents
    pure ("rated-for-environment", s!"  ({V.parts} parts, {V.pairs.length} ratings checked, each \
      covering its place; least room: {V.tightest}; ",
      ["ratings from the datasheets", "the conditions of each place (measured or specified)"])
  else if kind == "derating" then some <| do
    let V ← verifyDeratingJson contents
    pure ("within-derated-rating", s!"  ({deratingAdvice V}; ",
      ["ratings from the datasheets", "worst loads from the design", "the derating rule"])
  else if kind == "fmea" then some <| do
    let V ← verifyFmeaJson contents
    pure ("complete-fmea", s!"  ({fmeaAdvice V}; ",
      ["every way each part can fail is listed", "the ratings are right",
        "each action works as rated"])
  else if kind == "budget" then some <| do
    let V ← verifyBudgetJson contents
    pure ("within-allocation", s!"  ({budgetAdvice V}; ",
      ["own values of the items (weighed, measured or from datasheets)", "margins chosen"])
  else if kind == "risk" then some <| do
    let V ← verifyRiskJson contents
    pure ("below-limit",
      s!"  ({V.n} parts; {(fun (f, xs) => adviseOk f xs V.data.limit true "chance")
        (riskModel V.data)}; ",
      ["chances of the parts", "all causes, independent parts"])
  else if kind == "bill" then some <| do
    let V ← verifyBillJson contents
    pure ("within-budget",
      s!"  ({V.n} items, budget {V.data.budget}; ",
      ["largest quantities", "largest prices"])
  else if kind == "water" then some <| do
    let V ← verifyWaterJson contents
    pure ("iapws-if97",
      s!"  ({if V.liquid then "liquid" else "steam"} at {V.p} MPa, {V.T} K; ",
      ["the measured pressure and temperature"])
  else if kind == "boiler" then some <| do
    let V ← verifyBoilerJson contents
    pure ("heat-balance",
      s!"  ({V.data.flow} kg/s from {V.data.heat} kW; ",
      ["measured pressures, temperatures, flow", "heat losses"])
  else if kind == "turbine" then some <| do
    let V ← verifyTurbineJson contents
    pure ("power-balance",
      s!"  ({V.data.flow} kg/s, {V.data.power} kW; ",
      ["measured pressures, temperatures, flow"])
  else if kind == "wet-steam" then some <| do
    let V ← verifyWetSteamJson contents
    pure ("iapws-if97",
      s!"  (wet steam at {V.T} K, dryness {V.x}; ",
      ["the measured temperature and dryness"])
  else if kind == "wet-turbine" then some <| do
    let V ← verifyWetTurbineJson contents
    pure ("power-balance",
      s!"  ({V.data.flow} kg/s, {V.data.power} kW, wet outlet; ",
      ["measured pressures, temperatures, flow, outlet dryness"])
  else if kind == "cables" then some <| do
    let V ← verifyCablesJson contents
    pure ("within-limit",
      s!"  ({V.n} circuits; ",
      ["resistivity at the working temperature", "lengths", "largest currents"])
  else if kind == "pv-string" then some <| do
    let V ← verifyPVStringJson contents
    pure ("within-limit",
      s!"  ({V.n} modules, limit {V.vmax} V; ",
      ["datasheet values", "coldest cell temperature on site"])
  else if kind == "erlang" then some <| do
    let V ← verifyErlangJson contents
    pure ("enough-lines",
      s!"  ({V.n} lines; ",
      ["measured traffic in the busy hour"])
  else if kind == "clash" then some <| do
    let V ← verifyClashJson contents
    pure ("list-exact",
      s!"  ({V.n} boxes, {V.pairs.length} clashes; ",
      ["boxes taken from the model"])
  else if kind == "fibre" then some <| do
    let V ← verifyFibreJson contents
    pure ("link-works",
      s!"  ({V.L} km; ",
      ["measured losses", "datasheet of the receiver"])
  else if kind == "joists" then some <| do
    let V ← verifyJoistsJson contents
    pure ("within-limit",
      s!"  ({V.k} joists; ",
      ["loads", "modulus of the timber grade", "sections"])
  else if kind == "reverberation" then some <| do
    let V ← verifyReverbJson contents
    pure ("within-target",
      s!"  ({V.n} surfaces, target {V.T} s; ",
      ["absorption coefficients of the materials", "room geometry"])
  else if kind == "vessel" then some <| do
    let V ← verifyVesselJson contents
    pure ("within-allowable",
      s!"  (hoop stress {V.v.hoop}; ",
      ["allowable stress from the design code", "measured thickness"])
  else none

/-- Kinds reported by a verdict, a message and the evidence still needed (2). -/
def simpleKindsB (kind contents : String) :
    Option (Except String (String × String × List String)) :=
  if kind == "retaining-wall" then some <| do
    let V ← verifyRetainingWallJson contents
    pure ("stable",
      s!"  (factor {V.w.factor}; ",
      ["soil tests", "friction under the base"])
  else if kind == "crack" then some <| do
    let V ← verifyCrackJson contents
    pure ("below-critical",
      s!"  (crack {V.c.size} m; ",
      ["toughness test of the material", "inspection that finds cracks of this size"])
  else if kind == "bearing" then some <| do
    let V ← verifyBearingJson contents
    pure ("within-life",
      s!"  ({V.n} loads; ",
      ["catalogue rating", "measured duty"])
  else if kind == "weight-balance" then some <| do
    let V ← verifyWeightBalanceJson contents
    pure ("within-limits",
      s!"  ({V.n} items; ",
      ["weighing report of the aircraft", "limits from the flight manual"])
  else if kind == "hazard" then some <| do
    let V ← verifyHazardJson contents
    pure ("index-below-one",
      s!"  ({V.n} chemicals; ",
      ["measured concentrations", "reference doses and exposure values from the method followed"])
  else if kind == "parcel-area" then some <| do
    let V ← verifyParcelJson contents
    pure ("area-exact",
      s!"  ({V.n} corners, {V.A} m²; ",
      ["surveyed coordinates"])
  else if kind == "ald" then some <| do
    let V ← verifyAldJson contents
    pure ("target-reached",
      s!"  ({V.n} cycles; ",
      ["growth per cycle measured on the tool"])
  else if kind == "irrigation" then some <| do
    let V ← verifyIrrigationJson contents
    pure ("need-covered",
      s!"  ({V.W} mm applied; ",
      ["reference evapotranspiration", "crop coefficient", "effective rain"])
  else if kind == "aeration" then some <| do
    let V ← verifyAerationJson contents
    pure ("enough-oxygen",
      s!"  (kLa {V.kLa} per hour; ",
      ["kLa measured in the tank", "largest uptake of the culture"])
  else if kind == "remediation" then some <| do
    let V ← verifyRemediationJson contents
    pure ("target-reached",
      s!"  (at {V.t} days; ",
      ["decay rate measured on the site", "start level"])
  else if kind == "following" then some <| do
    let V ← verifyFollowingJson contents
    pure ("no-collision",
      s!"  (gap {V.g} m; ",
      ["braking of both cars on this road", "reaction time of the driver"])
  else if kind == "ramp" then some <| do
    let V ← verifyRampJson contents
    pure ("within-slope",
      s!"  ({V.L} m long; ",
      ["largest slope from the accessibility rule that applies"])
  else if kind == "capacity" then some <| do
    let V ← verifyCapacityJson contents
    pure ("within-capacity",
      s!"  ({V.n} items; ",
      ["capacities from the design", "demands from the loads"])
  else if kind == "draught" then some <| do
    let V ← verifyDraughtJson contents
    pure ("within-draught",
      s!"  ({V.T} m measured; ",
      ["draught read at the marks", "density of the water"])
  else if kind == "loan" then some <| do
    let V ← verifyLoanJson contents
    pure ("repaid",
      s!"  ({V.n} payments; ",
      ["loan contract"])
  else if kind == "traverse" then some <| do
    let V ← verifyTraverseJson contents
    pure ("closes",
      s!"  ({V.n} legs; ",
      ["measured angles and distances"])
  else if kind == "runoff" then some <| do
    let V ← verifyRunoffJson contents
    pure ("within-limit",
      s!"  ({V.n} surfaces; ",
      ["runoff coefficients from the method followed", "limit from the drainage rule"])
  else if kind == "compost" then some <| do
    let V ← verifyCompostJson contents
    pure ("in-range",
      s!"  ({V.k} ingredients; ",
      ["carbon and nitrogen measured on the ingredients"])
  else if kind == "conveyor" then some <| do
    let V ← verifyConveyorJson contents
    pure ("enough-flow",
      s!"  ({V.v} m/s; ",
      ["bulk density of the material", "filled cross-section of the belt"])
  else if kind == "torsion-box" then some <| do
    let V ← verifyTorsionBoxJson contents
    pure ("within-allowable",
      s!"  (wall {showShort V.t} m; {(fun (f, xs) => adviseOk f xs (V.τa / pascalsPerMPa) true
        "shear stress in MPa") (torsionModel V.T V.A V.t)}; ",
      ["allowed shear stress of the material", "torque from the load cases"])
  else if kind == "pcr" then some <| do
    let V ← verifyPcrJson contents
    pure ("target-reached",
      s!"  ({V.n} cycles; ",
      ["efficiency measured on the assay"])
  else if kind == "bragg" then some <| do
    let V ← verifyBraggJson contents
    pure ("quarter-wave",
      s!"  ({V.k} layers; ",
      ["refractive indices measured at the wavelength"])
  else if kind == "sprayer" then some <| do
    let V ← verifySprayerJson contents
    pure ("within-rate",
      s!"  ({showShort V.v} m/s; {(fun (f, xs) => adviseOk f xs (V.R * litresPerHectare) true
        "rate in L/ha") (sprayerModel V.q V.v V.w)}; ",
      ["nozzle flow measured on the sprayer", "largest rate from the product label"])
  else if kind == "stall" then some <| do
    let V ← verifyStallJson contents
    pure ("above-stall",
      s!"  ({showShort V.v} m/s; \
        {(fun (f, xs) => adviseOk f xs V.W false "lift") (stallModel V.ρ V.v V.S V.CL)}; ",
      ["largest lift coefficient from tests", "weight from the weighing report"])
  else if kind == "sterilization" then some <| do
    let V ← verifySterilizationJson contents
    pure ("target-reached",
      s!"  ({V.n} reductions; ",
      ["D-value measured for the organism and the conditions"])
  else if kind == "deadweight" then some <| do
    let V ← verifyDeadweightJson contents
    pure ("cargo-fits",
      s!"  ({showShort V.x} t of cargo; {(fun (f, xs) => adviseOk f xs V.x false
        "cargo the ship can take") (deadweightModel V.Δ V.L V.w)}; ",
      ["displacement from the hydrostatic tables", "lightship from the inclining test"])
  else if kind == "grade" then some <| do
    let V ← verifyGradeJson contents
    pure ("climbs",
      s!"  (grade {showShort V.s}; \
        {(fun (f, xs) => adviseOk f xs V.F true "force needed") (gradeModel V.m V.g V.f V.s)}; ",
      ["force at the wheels from the powertrain data", "rolling coefficient of the tyres"])
  else if kind == "biogas" then some <| do
    let V ← verifyBiogasJson contents
    pure ("enough-energy",
      s!"  ({V.VS} kg fed; ",
      ["methane yield measured on the feed"])
  else if kind == "contour" then some <| do
    let V ← verifyContourJson contents
    pure ("height-exact",
      s!"  ({V.z} m; ",
      ["surveyed heights of the two points"])
  else if kind == "break-even" then some <| do
    let V ← verifyBreakEvenJson contents
    pure ("no-loss",
      s!"  ({V.q} units; ",
      ["prices and costs from the business plan"])
  else if kind == "scaffold" then some <| do
    let V ← verifyScaffoldJson contents
    pure ("oxygen-everywhere",
      s!"  ({showShort V.L} m thick; {(fun (f, xs) => adviseOk f xs 1 true
        "oxygen need over supply") (scaffoldModel V.C₀ V.Q V.D V.L)}; ",
      ["oxygen consumption of the cells", "diffusivity in the scaffold"])
  else if kind == "thermal-shock" then some <| do
    let V ← verifyThermalShockJson contents
    pure ("survives",
      s!"  (jump {showShort V.ΔT} K; {(fun (f, xs) => adviseOk f xs V.σf true
        "thermal stress") (thermalShockModel V.E V.α V.ν V.ΔT)}; ",
      ["strength from tests of the material", "elastic and thermal data of the material"])
  else if kind == "motion-profile" then some <| do
    let V ← verifyMotionProfileJson contents
    pure ("within-time",
      s!"  ({V.d} m; ",
      ["speed and acceleration limits of the axis"])
  else if kind == "divider" then some <| do
    let V ← verifyDividerJson contents
    let note ← match Lean.Json.parse contents >>= Lean.FromJson.fromJson? with
      | .ok (c : DividerLit) => dividerSeriesNote c
      | .error e => throw e
    pure ("within-window",
      s!"  ({V.Vs} V supply; {note}",
      ["tolerances from the resistor datasheets"])
  else if kind == "recycling" then some <| do
    let V ← verifyRecyclingJson contents
    pure ("target-reached",
      s!"  ({V.n} streams; ",
      ["weighbridge records of the streams"])
  else if kind == "risk-reserve" then some <| do
    let V ← verifyRiskReserveJson contents
    pure ("covered",
      s!"  ({V.n} risks; ",
      ["risk register with probabilities and costs"])
  else if kind == "landauer" then some <| do
    let V ← verifyLandauerJson contents
    pure ("enough-conductance",
      s!"  ({V.N} channels; ",
      ["transmissions measured or computed for the device"])
  else if kind == "linear-system" then some <| do
    let V ← verifyLinearSystemJson contents
    pure ("error-bounded",
      s!"  ({V.n} unknowns, error at most {showDecUp (V.ρ / (1 - V.q)) 9}; ",
      ["the model K and f describe the real system"])
  else if kind == "sparse-system" then some <| do
    let V ← verifySparseSystemJson contents
    pure ("error-bounded",
      s!"  ({V.I.K.size} unknowns, {V.I.nnzK} entries in K, {V.I.nnzL} in the factor; \
        stiffness at least {showDec V.μ 9}, error at most {showDecUp V.I.bound 9} in every \
        entry; ",
      ["the model K and f describe the real system"])
  else if kind == "plastic-collapse" then some <| do
    let V ← verifyPlasticCollapseJson contents
    pure ("carries-required",
      s!"  (collapse factor between {showDec V.μ 4} and {showDecUp V.upper 4}; ",
      ["capacities of the members", "ductility of the members", "separate buckling checks"])
  else if kind == "lp-optimal" then some <| do
    let V ← verifyLPOptimalJson contents
    pure ("optimal-within-gap",
      s!"  (cost {showDec (V.c ⬝ᵥ V.x) 4}; ",
      ["the model A, b, c describes the real problem"])
  else if kind == "combinations" then some <| do
    let V ← verifyCombinationsJson contents
    pure ("all-combinations",
      s!"  ({V.p} points, {V.a} actions; ",
      ["effects from a linear analysis of the structure",
        "factor ranges from the standard followed",
        "capacities from the design checks"])
  else if kind == "robust" then some <| do
    let V ← verifyRobustJson contents
    let lit ← (Json.parse contents >>= fromJson? (α := RobustLit))
    let margins := if lit.margins == some true then
      s!"; {(robustMargins V (lit.inputs.map (·.name))).text}" else ""
    let aged := lit.inputs.filter (·.drift.isSome)
    let life := if aged.isEmpty then "" else
      s!"; with drift over the service life for {", ".intercalate
        (aged.toList.map fun i => s!"{i.name} (±{showShort (((i.drift.map (·.toRat)).getD 0)
          * 100)}%)")}"
    pure ("within-limits-for-all-inputs",
      s!"  ({match V.I with
        | some I => s!"formula in [{showDec I.lo 4}, {showDecUp I.hi 4}] on the whole box"
        | none => "checked piece by piece"}{life}{margins}; ",
      ["the formula is the right model", "the input ranges cover the real values"])
  else if kind == "potential-network" then some <| do
    let V ← verifyPotentialNetworkJson contents
    pure ("network-within-limits",
      s!"  ({V.n} free nodes, {V.B} branches, error at most {showDecUp (V.ρ / (1 - V.q)) 9}; ",
      ["the network is the right model of the system", "the conductances and sources are right"])
  else if kind == "buckling" then some <| do
    let V ← verifyBucklingJson contents
    let lit ← (Json.parse contents >>= fromJson? (α := BucklingLit))
    let W ← verifyBucklingModes lit
    let modes := match W with
      | some W => String.join (W.claims.map fun (c : ℕ × ℚ × ℚ) =>
          s!"; buckling factor {c.1} lies in [{showDec c.2.1 4}, {showDecUp c.2.2 4})") ++
        String.join (W.shapes.map fun (s : ℕ × ℚ × ℚ × (Fin W.n → ℚ) × ℚ) =>
          s!"; buckled shape {s.1} has MAC at least {showDec s.2.2.2.2 9} with the true one")
      | none => ""
    pure ("stable-up-to-factor",
      s!"  (stable for every load factor up to {showDec V.factor 4}{modes}{
        if V.hasTrial then s!", not stable from {showDecUp (Englib.quadForm V.K V.x /
          Englib.quadForm V.B V.x) 4}" else ""}{
        if V.hasSecond then s!"; at factor {showDec V.level 4} the only displacement is within {
          showDec V.limit 6}" else ""}; ",
      ["K and KG are the right model of the structure",
        "loads keep their direction (no follower loads)",
        if V.hasSecond then "the load includes the imperfections; no yielding or large rotations"
        else "imperfections and plasticity are checked separately"])
  else if kind == "root" then some <| do
    let V ← verifyRootJson contents
    pure (if V.unique then "unique-root-in-range" else "root-in-range",
      s!"  ({if V.unique then "the only root" else "a root"} lies in [{
        showDec (V.box[V.k]'V.hk).lo 9}, {showDecUp (V.box[V.k]'V.hk).hi 9}]; ",
      ["the equation is the right model",
        "the other input ranges cover the real values",
        if V.unique then "a root outside the range is not ruled out"
        else "if several roots exist, the right one was bracketed"])
  else if kind == "equations" then some <| do
    let V ← verifyEquationsJson contents
    let ranges := V.hull.toList.map fun I => s!"[{showDec I.lo 9}, {showDecUp I.hi 9}]"
    pure ("unique-solution-in-box",
      s!"  (for every value of the parameters, exactly one solution in the box of its piece; {
        V.boxes} box{if V.boxes = 1 then "" else "es"}; the unknowns lie in {
        ", ".intercalate ranges}; ",
      ["the equations are the right model",
        "the parameter ranges cover the real values",
        "a solution outside the boxes is not ruled out"])
  else if kind == "mode-frequencies" then some <| do
    let V ← verifyModeFrequenciesJson contents
    let claims := V.claims.map fun (k, lo, hi) =>
      s!"frequency {k} in [{showDec lo 6}, {showDecUp hi 6}) Hz"
    let shapes := V.shapes.map fun (k, _, _, _, mac) =>
      s!"shape of mode {k}: MAC ≥ {showDec mac 9}"
    let claims := claims ++ shapes
    pure ("frequencies-located",
      s!"  ({"; ".intercalate claims}; counted from the lowest, with repeats); ",
      ["K and M are the right model of the structure (stiffness, mass, supports)",
        "damping and nonlinear effects are not included",
        "a MAC here weighs each point by its mass (vᵀMφ)² / (vᵀMv · φᵀMφ)"])
  else if kind == "fault-tree" then some <| do
    let V ← verifyFaultTreeJson contents
    let hi := (FaultTree.bounds V.indep V.p V.t).2
    pure ("probability-bounded",
      s!"  (the top event's probability is at most {showDecUp hi 12}, within the limit \
        {showDec V.limit 12}; {if V.indep then "independent basic events" else
          "no independence assumed"}; {V.singleText}); ",
      ["the tree lists every way the system can fail (no missing event or path)",
        "the probability ranges of the basic events are right, over the same period",
        if V.indep then "the basic events are independent (no common cause)"
        else "nothing (any dependence is covered)"])
  else if kind == "design-code" then some <| do
    let V ← verifyDesignCodeJson contents
    let clauses := V.checks.map fun c => s!"{c.name} ({c.clause})"
    pure ("complies-as-transcribed",
      s!"  ({V.checks.length} checks of {V.ref.identifier}, {V.ref.edition}, hold for every \
        input in range: {", ".intercalate clauses}); ",
      [s!"NEEDS REVIEW: the formulas and constants are a faithful copy of the cited clauses of \
          {V.ref.identifier} (Englib does not check this)",
        "the text is in force for this case, place and date, and its scope covers the case",
        "the input ranges cover the real case (materials, dimensions, loads)"])
  else if kind == "bar-error" then some <| do
    let V ← verifyBarErrorJson contents
    pure ("error-bounded",
      s!"  (every exact solution is within {showDecUp V.tol 9} of the finite element solution, \
        at every point of the bar, {V.B.N} elements; the smallest bound this check can prove \
        is about {showDecUp V.tolMin 9}); ",
      ["the equation -a u'' + c u = load, its constants and its end values are the right model",
        "the exact solution is smooth (twice differentiable, with a continuous second \
          derivative)",
        "the bound is for this model only, not for modelling errors"])
  else if kind == "plate-error" then some <| do
    let V ← verifyPlateErrorJson contents
    let lit ← (Json.parse contents >>= fromJson? (α := PlateErrorLit))
    let G ← verifyPlateGoal lit
    let goal := match G with
      | some G => s!"; for every exact solution, Σ ∫ weight · u lies in [{showDec G.lo 9}, \
          {showDecUp G.hi 9}]"
      | none => ""
    pure ("error-bounded",
      s!"  (the energy of the error of every exact solution, \
        Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²), is at most {showDecUp V.tol 9}², \
        on {V.P.N} × {V.P.M} cells{goal}); ",
      ["the equation -a Δu + c u = f, its constants, its load and its edge conditions are the \
          right model",
        "the exact solution is smooth inside each cell (continuous second derivatives), with \
          the same value and flow on both sides of each cell edge",
        if lit.goal.isSome then "the dual problem (load = weight, held edges at 0) has an exact \
          solution of the same kind"
        else "the bound is on the energy of the error, not on the error at each point"])
  else if kind == "brick-error" then some <| do
    let V ← verifyBrickErrorJson contents
    pure ("error-bounded",
      s!"  (the energy of the error of every exact solution, \
        Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²), is at most {showDecUp V.tol 9}², \
        on {V.P.N} × {V.P.M} × {V.P.K} bricks); ",
      ["the equation -a Δu + c u = f, its constants, its load and its face conditions are the \
          right model",
        "the exact solution is smooth inside each brick (continuous second derivatives), with \
          the same value and flow on both sides of each face; its slope may grow without limit \
          along edges and at corners, but more slowly than 1/distance",
        "the bound is on the energy of the error, not on the error at each point"])
  else if kind == "tri-error" then some <| do
    let lit ← (Json.parse contents >>= fromJson? (α := TriErrorLit))
    let V ← verifyTriError lit
    let G ← verifyTriGoal lit
    let goal := match G with
      | some G => s!"; for every solution, the quantity Σ ∫ (weight · u + weightX · ∂u/∂x + \
          weightY · ∂u/∂y) lies in [{showDec G.lo 9}, {showDecUp G.hi 9}]"
      | none => ""
    pure ("error-bounded",
      s!"  (the energy of the error of every solution, \
        Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²), is at most {showDecUp V.tol 9}², \
        on {V.M.n} triangles{goal}); ",
      ["the equation -div (a ∇u) + c u = f, its constants, its load and its side conditions \
          are the right model",
        "the region made of the triangles has the right shape (the checker proves that they \
          do not overlap, but not that they match the drawing of the part)",
        "the true solution has a slope of finite energy and solves the model in the weak sense; \
          its slope may grow without limit near corners",
        "the bound is on the energy of the error, not on the error at each point; a \
          quantity of interest (goal) is an integral, never the value at one point",
        "with a goal: the dual problem has a solution of the same kind"])
  else if kind == "frequency-bands" then some <| do
    let V ← verifyFrequencyBandsJson contents
    let above := match V.above with
      | some f => s!"every natural frequency is above {showDec f 6} Hz"
      | none => "no lower limit asked"
    let bands := V.bands.map fun (a, b) => s!"[{showDec a 6}, {showDecUp b 6}]"
    pure ("frequencies-out-of-bands",
      s!"  ({above}{if bands.isEmpty then "" else
        s!"; none lies in {", ".intercalate bands} Hz"}; ",
      ["K and M are the right model of the structure (stiffness, mass, supports)",
        "the bands cover every exciting frequency, with margins",
        "damping and nonlinear effects are not included"])
  else if kind == "trajectory" then some <| do
    let V ← verifyTrajectoryJson contents
    pure ("trajectory-within-limits",
      s!"  (every true solution stays within {showDecUp V.worst 9} of the path in every value{
        if V.coords.isSome then " (errors measured in the new coordinates" ++
          (if V.changes = 0 then ")" else s!", found again {V.changes} times along the way)")
        else ""}, from {
        showDec (V.T 0) 6} to {showDecUp (V.T V.N) 6}, and within the limits; ",
      ["the equations are the right model",
        "the true start is within startError of the first state",
        "the parameter ranges cover the real values"])
  else none

/-- Kinds reported by a verdict, a message and the evidence still needed (3). -/
def simpleKindsC (kind contents : String) :
    Option (Except String (String × String × List String)) :=
  if kind == "space-frame" then some <| do
    let V ← verifySpaceFrameJson contents
    pure ("balanced-and-strong",
      s!"  (equilibrium of every member and node, six components each, and strength of \
        {V.m} members in their own axes; ",
      ["ductile members and joints (static theorem), or an elastic state",
        "the loads and strengths are the right ones, and the linear interaction of axial \
          force and the two bending moments is safe for these sections",
        "buckling (of members, lateral-torsional, local), warping, deflections and \
          second-order effects are checked elsewhere"])
  else if kind == "formula-cases" then some <| do
    let V ← verifyFormulaCasesJson contents
    pure ("table-exact",
      s!"  ({V.cases.length} cases: exactly one applies at every point of the domain; each \
        formula has a range on its region{if V.monotone.isEmpty then "" else
          s!"; {V.monotone.length} monotonicity claims hold"}{if V.joins.isEmpty then "" else
          s!"; {V.joins.length} joins within their tolerance"}; ",
      ["that the cases and formulas are a faithful copy of the rule cited (review by a \
          qualified person)", "that the domain covers the real cases"])
  else if kind == "modal-combination" then some <| do
    let V ← verifyModalCombinationJson contents
    pure ("bounds-exact",
      s!"  ({V.responses.length} combined values by {if V.cqc then "CQC" else "SRSS"} lie \
        between their claimed bounds; ",
      ["the peak of each mode, from a response spectrum (checked elsewhere)",
        "that the rule estimates the peak of the total response (random vibration theory)"] ++
        (if V.cqc then ["one damping ratio for all modes; Der Kiureghian's (1981) correlation"]
         else ["the modes are well apart (SRSS ignores their correlation)"]))
  else if kind == "rc-interaction" then some <| do
    let V ← verifyRCInteractionJson contents
    pure ("points-exact",
      s!"  ({V.points.length} planes of strain, each within the strain limits, give exactly \
        the claimed axial forces and moments (integrals of the stresses over the section); ",
      ["the laws of the concrete and the steel and their numbers (from a code or tests)",
        "plane sections, no slip of the bars, no tension in the concrete; the concrete where \
          the bars are is not subtracted",
        "the rules of a code on the planes of strain (for example in uniform compression) \
          are checked elsewhere"])
  else if kind == "dlti-lqr" then some <| do
    let V ← verifyLQRJson contents
    pure ("near-optimal",
      s!"  (the gain F is within the factor 1 + {exactText V.cert.gap} of the best: from every \
        starting state x0 it costs at most x0' P x0, and no input that brings the state to \
        rest costs less than x0' Pl x0; states = {V.n}, inputs = {V.m}; ",
      ["the model A, B is the real plant (an uncertain plant needs a robust certificate)",
        "the weights Q, R express what matters"])
  else if kind == "servo-tracking" then some <| do
    let V ← verifyServoJson contents
    let sq (r : ℚ) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
    let shown := ", ".intercalate ((List.finRange V.p).map fun j =>
      s!"|{V.names j}| ≤ {sq (V.cert.b2 j)}")
    pure ("tracking-bounded",
      s!"  (at every step, for every planned motion of the model, every feedforward error \
        and load with |δ|² + |d|² ≤ {exactText V.cert.mu}, from an error in the ellipsoid: \
        {shown}; ",
      ["the model A, B, E is the real axis, and the planned motion is a motion of it \
          (a mismatch counts in δ)",
        "the bound on the loads and on the feedforward error",
        "no saturation of the motor: the feedforward plus the bound on the correction stays \
          within its limit"])
  else if kind == "dlti-small-gain" then some <| do
    let V ← verifySmallGainJson contents
    let sq (r : ℚ) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
    pure ("loop-gain-below-one",
      s!"  (gains γ₁ ≤ {sq V.c₁.gamma2} and γ₂ ≤ {sq V.c₂.gamma2}, loop gain \
        γ₁γ₂ ≤ {sq (V.c₁.gamma2 * V.c₂.gamma2)} < 1: the loop cannot build up energy, and from \
        rest without outside inputs its outputs stay zero; ",
      ["each model is the real system, or the second bounds every error the first leaves \
          out (its gain from tests or a model of the neglected dynamics)",
        "the loop has a solution (with direct feedthroughs in both systems)"])
  else if kind == "sliding-mode" then some <| do
    let V ← verifySlidingModeJson contents
    let t := exactText
    pure ("robust-tracking",
      s!"  (for every model error |d| ≤ {t V.D.F}: the sliding variable is within the layer \
        {t V.D.phi} from t = {t V.D.reach} on, and the tracking error never exceeds \
        {t V.D.peak}, then tends to within phi/lambda = {t (V.D.phi / V.D.lam)}; ",
      ["the model error stays within F (the model of the plant and the bound on the load)",
        "the switching term delivers s·c ≥ k·|s| outside the layer, so the command is not \
          saturated by the actuator",
        "continuous time: the sampling of a digital controller and measurement noise are not \
          modelled"])
  else if kind == "feedback-linearization" then some <| do
    let V ← verifyFeedbackLinJson contents
    pure ((if V.closed.isSome then "linearized-and-decaying" else "linearized"),
      s!"  (in the coordinates z = T(x), {V.r} of them, the feedback makes the {V.n}-state \
        system exactly linear, z' = A z + B v, for every motion{if V.closed.isSome then
          "; with v = K z the coordinates decay exponentially (Lyapunov certificate of \
            A + B K)" else ""}; ",
      ["the polynomial model f, g is the real system (a non-polynomial term, such as a sine, \
          replaced by a polynomial leaves an error to bound)",
        "the commands the feedback asks for stay within the actuator's limits",
        "that T(x) determines x, if a bound on x is wanted"])
  else if kind == "polygon-section" then some <| do
    let V ← verifyPolygonSectionJson contents
    pure ("properties-exact",
      s!"  (area {showShort V.area}, centroid ({showShort V.cy}, {showShort V.cz}), \
        Iy {showShort V.Iy}, Iz {showShort V.Iz}, Iyz {showShort V.Iyz}, exact; {V.h} holes; \
        rings simple and apart, holes inside; ",
      ["the corners are those of the real cross-section (from the drawing)",
        "the sums over the edges are the integrals over the region (Green's theorem), and a \
          simple ring bounds one region (Jordan curve theorem): standard mathematics"])
  else none

/-- Kinds reported by a verdict, a message and the evidence still needed. -/
def simpleKind (kind contents : String) :
    Option (Except String (String × String × List String)) :=
  match simpleKindsA kind contents with
  | some r => some r
  | none => match simpleKindsB kind contents with
    | some r => some r
    | none => simpleKindsC kind contents

/-- Check the certificate files named in `args` and print one verdict per file. Returns the exit
status: `0` all verified, `1` at least one rejected, `2` usage or I/O error. -/
def run (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then
    IO.eprintln usage
    return 2
  let full := args.contains "--report"
  let json := args.contains "--json" || full
  let files := args.filter fun a => a != "--json" && a != "--report"
  let commit ← IO.getEnv "ENGLIB_COMMIT"
  if files.isEmpty then
    IO.eprintln usage
    return 2
  let mut failed := false
  for path in files do
    let contents ← try IO.FS.readFile path catch e => do
      IO.eprintln s!"englib-check: cannot read {path}: {e}"
      return 2
    let report (ok : Bool) (fields : List (String × Json)) (text : String) : IO Unit := do
      if json then
        let summary := ((text.trimAscii.toString.dropPrefix ": ").toString.dropPrefix "(").toString
        let k := (certKind contents).toOption.getD "truss-equilibrium"
        let g := kindGuarantees.lookup k
        let extra : List (String × Json) := if full then
            [("sha256", toJson (Sha256.hex contents.toUTF8)), ("englib", toJson englibVersion),
              ("commit", toJson commit), ("lean", toJson Lean.versionString),
              ("verifier", toJson (g.map (·.1))), ("guarantee", toJson (g.map (·.2)))]
          else []
        IO.println <| Json.compress <|
          Json.mkObj ([("file", toJson path), ("ok", toJson ok), ("summary", toJson summary)] ++
            fields ++ extra)
      else
        IO.println s!"{if ok then "OK  " else "FAIL"} {path}{text}"
    let kind := (certKind contents).toOption.getD "truss-equilibrium"
    if let some f := unknownField kind contents then
      failed := true
      let e := s!"unknown field \"{f}\" for kind {kind} (check its spelling; the accepted \
        fields are in schemas/)"
      report false [("kind", kind), ("error", e)] s!": {e}"
      continue
    if kind == "requirements" then
      -- check each certificate it points to (relative to this file), then the tracing
      let dir := (System.FilePath.mk path).parent.getD "."
      let lit := Json.parse contents >>= fromJson? (α := RequirementsLit)
      let mut results : List (String × Option String) := []
      for ref in (lit.toOption.map requirementCertificates).getD [] do
        let why ← try
            let txt ← IO.FS.readFile (dir / ref)
            let k := (certKind txt).toOption.getD "truss-equilibrium"
            pure <| match simpleKind k txt with
              | some (.ok _) => none
              | some (.error e) => some e
              | none => some s!"the kind {k} cannot be used as evidence yet: check it on its own"
          catch _ => pure (some "cannot read the file")
        results := (ref, why) :: results
      let certs := fun ref => ((results.find? (·.1 == ref)).map (·.2)).getD (some "not checked")
      match lit >>= fun c => verifyRequirements c certs with
      | .ok V =>
        let ev := V.unchecked
        report true [("kind", kind), ("verdict", "traced"), ("evidenceNeeded", toJson ev)]
          s!"  ({V.n} requirements, each shown or split; Englib certificates checked: \
            {V.certificates}; evidence still needed: {ev})"
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if let some r := simpleKind kind contents then
      match r with
      | .ok (verdict, msg, evidence) =>
        report true [("kind", kind), ("verdict", verdict), ("evidenceNeeded", toJson evidence)]
          (msg ++ s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-lyapunov" then
      match verifyLyapunovJson contents with
      | .ok V =>
        let rho := toString V.cert.rho
        let factor : Fin V.n → ℚ := fun i => V.Pinv i i
        let factors := toJson ((List.finRange V.n).map fun i => toString (factor i))
        match V.disturbance with
        | none =>
          report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
            ("rho", rho), ("stateBoundFactors", factors)]
            (s!"  (exponentially stable: V(x_k) ≤ rho^k V(x_0), rho = {rho}; each state " ++
              s!"x_k,i^2 ≤ c_i rho^k V(x_0), c = {perStateText factor}; states = {V.n})")
        | some (_, η, γ) =>
          let ρ' := (1 + η) * V.cert.rho
          let B := (1 + 1 / η) * γ / (1 - ρ')
          let ub := B / V.cert.eps
          let ubs : Fin V.n → ℚ := fun i => factor i * B
          report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
            ("rho", rho), ("disturbedRate", toString ρ'), ("gamma", toString γ),
            ("ultimateBound", toString ub), ("stateBoundFactors", factors),
            ("ultimateBounds", toJson ((List.finRange V.n).map fun i => toString (ubs i)))]
            (s!"  (exponentially stable, rho = {rho}; with the bounded disturbance each " ++
              s!"state ends up within x_i^2 ≤ {perStateText ubs} (all states: " ++
              s!"≤ {showShort ub}); states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-switched-lyapunov" then
      match verifySwitchedJson contents with
      | .ok V =>
        let rho := toString V.cert.rho
        let factor : Fin V.n → ℚ := fun i => V.Pinv i i
        report true [("kind", kind), ("verdict", "exponentially-stable-under-switching"),
          ("states", V.n), ("modes", V.m), ("rho", rho),
          ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
          (s!"  (exponentially stable for every switching sequence, and for every matrix in " ++
            s!"the convex hull of the modes, even changing at every step: V(x_k) ≤ " ++
            s!"rho^k V(x_0), " ++
            s!"rho = {rho} ≈ {Float.ofInt V.cert.rho.num / Float.ofNat V.cert.rho.den}; " ++
            s!"each state x_k,i^2 ≤ c_i rho^k V(x_0), c = {perStateText factor}; " ++
            s!"modes = {V.m}, states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-sector" then
      match verifySectorJson contents with
      | .ok V =>
        let rho := toString V.cert.rho
        let factor : Fin V.n → ℚ := fun i => V.Pinv i i
        report true [("kind", kind), ("verdict", "stable-for-every-sector-nonlinearity"),
          ("states", V.n), ("channels", V.m), ("rho", rho),
          ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
          (s!"  (exponentially stable for every nonlinearity in the sectors, even one that " ++
            s!"changes with time: V(x_k) ≤ rho^k V(x_0), " ++
            s!"rho = {rho} ≈ {Float.ofInt V.cert.rho.num / Float.ofNat V.cert.rho.den}; " ++
            s!"each state x_k,i^2 ≤ c_i rho^k V(x_0), c = {perStateText factor}; " ++
            s!"channels = {V.m}, states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "ctlti-sector" then
      match verifyCTSectorJson contents with
      | .ok V =>
        let alpha := toString V.cert.alpha
        let factor : Fin V.n → ℚ := fun i => V.Pinv i i
        report true [("kind", kind), ("verdict", "stable-for-every-sector-nonlinearity"),
          ("states", V.n), ("channels", V.m), ("alpha", alpha),
          ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
          (s!"  (exponentially stable for every nonlinearity in the sectors, even one that " ++
            s!"changes with time: V(x(t)) ≤ e^(-2 alpha t) V(x(0)), " ++
            s!"alpha = {alpha} ≈ {Float.ofInt V.cert.alpha.num / Float.ofNat V.cert.alpha.den}; " ++
            s!"each state x_i(t)^2 ≤ c_i e^(-2 alpha t) V(x(0)), c = {perStateText factor}; " ++
            s!"channels = {V.m}, states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "ctlti-popov" then
      match verifyPopovJson contents with
      | .ok V =>
        let alpha := toString V.cert.alpha
        let factor : Fin V.n → ℚ := fun i => V.Pinv i i
        report true [("kind", kind), ("verdict", "stable-for-every-fixed-sector-nonlinearity"),
          ("states", V.n), ("channels", V.m), ("alpha", alpha),
          ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
          (s!"  (exponentially stable for every continuous nonlinearity f(y) in the sectors " ++
            s!"[0, k] that does not change with time: each state " ++
            s!"x_i(t)^2 ≤ c_i e^(-2 alpha t) x(0)ᵀQx(0), " ++
            s!"alpha = {alpha} ≈ {Float.ofInt V.cert.alpha.num / Float.ofNat V.cert.alpha.den}; " ++
            s!"c = {perStateText factor}; channels = {V.m}, states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-dwell-time" then
      match verifyDwellTimeJson contents with
      | .ok V =>
        let c := V.cert
        let theta := c.theta
        let approx (r : ℚ) : Float := Float.ofInt r.num / Float.ofNat r.den
        report true [("kind", kind), ("verdict", "stable-with-dwell-time"), ("states", V.n),
          ("modes", V.m), ("dwell", c.dwell), ("lambda", toString c.lam),
          ("jump", toString c.jump), ("theta", toString theta),
          ("thetaApprox", toJson (approx theta))]
          (s!"  (stable when any two switches are at least {c.dwell} steps apart: " ++
            s!"V(x_k) ≤ jump · theta^(k/{c.dwell}) V(x_0), theta = jump·lambda^{c.dwell} ≈ " ++
            s!"{approx theta}, lambda = {c.lam}, jump = {c.jump}; modes = {V.m}, " ++
            s!"states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-dwell-time-disturbance" then
      match verifyDisturbedDwellJson contents with
      | .ok V =>
        let c := V.cert
        let bound := c.jump * c.level
        let factor : Fin V.n → ℚ := fun i =>
          ((List.finRange V.r).map fun j => V.Q j i i).foldl max 0 * bound
        let sq (r : ℚ) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
        let stateText := ", ".intercalate ((List.finRange V.n).map fun i =>
          s!"|x_{i}| ≤ {sq (factor i)}")
        report true [("kind", kind), ("verdict", "bounded-with-dwell-time"), ("states", V.n),
          ("disturbances", V.m), ("modes", V.r), ("dwell", c.dwell),
          ("lambda", toString c.lam), ("jump", toString c.jump), ("mu", toString c.mu),
          ("level", toString c.level), ("bound", toString bound),
          ("stateBounds2", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
          (s!"  (bounded when any two switches are at least {c.dwell} steps apart and " ++
            s!"|w|² ≤ mu = {c.mu} at each step: from V(x_0) ≤ level = {c.level}, " ++
            s!"V(x_k) ≤ jump·level ≈ {sq bound ^ 2} at every step, so {stateText}; " ++
            s!"modes = {V.r}, states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-bounded-real" then
      match verifyBoundedRealJson contents with
      | .ok V =>
        let g2 := V.cert.gamma2
        let gamma := Float.sqrt (Float.ofInt g2.num / Float.ofNat g2.den)
        report true [("kind", kind), ("verdict", "gain-bounded"), ("states", V.n),
          ("inputs", V.m), ("outputs", V.p), ("gamma2", toString g2),
          ("gammaApprox", toJson gamma)]
          (s!"  (energy gain from w to z at most gamma, gamma^2 = {g2} (gamma ≈ {gamma}): " ++
            s!"from rest, sum |z_k|^2 ≤ gamma^2 sum |w_k|^2 for every disturbance; " ++
            s!"states = {V.n}, inputs = {V.m}, outputs = {V.p})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "ctlti-bounded-real" then
      match verifyCTBoundedRealJson contents with
      | .ok V =>
        let g2 := V.cert.gamma2
        let gamma := Float.sqrt (Float.ofInt g2.num / Float.ofNat g2.den)
        report true [("kind", kind), ("verdict", "gain-bounded"), ("states", V.n),
          ("inputs", V.m), ("outputs", V.p), ("gamma2", toString g2),
          ("gammaApprox", toJson gamma)]
          (s!"  (energy gain from w to z at most gamma, gamma^2 = {g2} (gamma ≈ {gamma}): " ++
            s!"from rest, integral of |z|^2 ≤ gamma^2 integral of |w|^2 for every " ++
            s!"continuous disturbance; states = {V.n}, inputs = {V.m}, outputs = {V.p})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-h2" || kind == "ctlti-h2" then
      let res : Except String (ℚ × ℕ × ℕ × ℕ) :=
        if kind == "dlti-h2" then
          (verifyH2Json contents).map fun V => (V.cert.nu, V.n, V.m, V.p)
        else (verifyCTH2Json contents).map fun V => (V.cert.nu, V.n, V.m, V.p)
      match res with
      | .ok (nu, n, m, p) =>
        let norm := Float.sqrt (Float.ofInt nu.num / Float.ofNat nu.den)
        let energy := if kind == "dlti-h2" then "sum over k of |z_j[k]|^2"
          else "integral of |z_j|^2"
        report true [("kind", kind), ("verdict", "h2-bounded"), ("states", n),
          ("inputs", m), ("outputs", p), ("nu", toString nu), ("h2NormApprox", toJson norm)]
          (s!"  (squared H2 norm at most nu = {nu} (norm ≈ {norm}): the impulse responses " ++
            s!"z_j from rest have total energy, sum over j of {energy}, at most nu; " ++
            s!"states = {n}, inputs = {m}, outputs = {p})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-passivity" || kind == "ctlti-passivity" then
      let res : Except String (ℚ × ℚ × ℕ × ℕ) :=
        if kind == "dlti-passivity" then
          (verifyPassivityJson contents).map fun V => (V.cert.nu, V.cert.rho, V.n, V.m)
        else (verifyCTPassivityJson contents).map fun V => (V.cert.nu, V.cert.rho, V.n, V.m)
      match res with
      | .ok (nu, rho, n, m) =>
        let (s, ww, zz) := if kind == "dlti-passivity" then
            ("sum over k of", "sum |w_k|^2", "sum |z_k|^2")
          else ("integral of", "integral of |w|^2", "integral of |z|^2")
        let verdict := if nu = 0 ∧ rho = 0 then "passive"
          else if 0 ≤ nu ∧ 0 ≤ rho then "strictly-passive" else "passive-with-shortage"
        report true [("kind", kind), ("verdict", verdict), ("states", n), ("ports", m),
          ("nu", toString nu), ("rho", toString rho)]
          (s!"  ({verdict}: from rest, nu {ww} + rho {zz} ≤ 2 {s} w . z for every input, " ++
            s!"nu = {nu}, rho = {rho}" ++
            (if 0 ≤ nu ∧ 0 ≤ rho then "; the system never gives back more energy than it " ++
              "received" else "") ++ s!"; states = {n}, ports = {m})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-invariant-ellipsoid" || kind == "ctlti-invariant-ellipsoid" then
      let res : Except String (ℚ × ℚ × ℕ × ℕ × List (String × ℚ) × ℕ) :=
        if kind == "dlti-invariant-ellipsoid" then
          (verifyInvariantEllipsoidJson contents).map fun V => (V.cert.lam, V.cert.mu, V.n, V.m,
            (List.finRange V.q).map (fun j => (V.names j, V.cert.b2 j)), V.starts.length)
        else (verifyCTInvariantEllipsoidJson contents).map fun V => (V.cert.alpha, V.cert.mu,
            V.n, V.m, (List.finRange V.q).map (fun j => (V.names j, V.cert.b2 j)),
            V.starts.length)
      match res with
      | .ok (rate, mu, n, m, lims, ns) =>
        let sq (r : ℚ) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
        let (when, rname) := if kind == "dlti-invariant-ellipsoid" then
            ("at every step", "lambda") else ("at every time", "alpha")
        let limText := ", ".intercalate (lims.map fun (nm, b2) => s!"|{nm}| ≤ {sq b2}")
        report true [("kind", kind), ("verdict", "invariant"), ("states", n),
          ("disturbances", m), (rname, toString rate), ("mu", toString mu), ("starts", ns),
          ("limits", toJson (lims.map fun (nm, b2) =>
            Json.mkObj [("name", nm), ("b2", toString b2), ("bApprox", toJson (sq b2))]))]
          (s!"  (invariant: a state that starts in x'Px ≤ 1 stays in it {when}, for every " ++
            s!"disturbance with |w|² ≤ mu = {mu}, and there " ++
            (if lims.isEmpty then "no limit was given" else limText) ++
            (if ns = 0 then "" else s!"; the {ns} given starts lie in it, so these limits " ++
              "hold from every state in their convex hull") ++
            s!"; {rname} = {rate}, states = {n}, disturbances = {m})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dlti-switched-invariant-ellipsoid" then
      match verifySwitchedEllipsoidJson contents with
      | .ok V =>
        let lims := (List.finRange V.q).map fun j => (V.names j, V.cert.b2 j)
        let sq (r : ℚ) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
        let limText := ", ".intercalate (lims.map fun (nm, b2) => s!"|{nm}| ≤ {sq b2}")
        let ns := V.starts.length
        report true [("kind", kind), ("verdict", "invariant-under-switching"),
          ("states", V.n), ("disturbances", V.m), ("modes", V.r), ("starts", ns),
          ("lambda", toString V.cert.lam), ("mu", toString V.cert.mu),
          ("limits", toJson (lims.map fun (nm, b2) =>
            Json.mkObj [("name", nm), ("b2", toString b2), ("bApprox", toJson (sq b2))]))]
          (s!"  (invariant under every switching sequence, and for every closed loop in the " ++
            s!"convex hull of the modes: a state that starts in " ++
            s!"x'Px ≤ 1 stays in it at every step, whatever the mode, for every " ++
            s!"disturbance with |w|² ≤ mu = {V.cert.mu}, and there " ++
            (if lims.isEmpty then "no limit was given" else limText) ++
            (if ns = 0 then "" else s!"; the {ns} given starts lie in it, so these limits " ++
              "hold from every state in their convex hull") ++
            s!"; lambda = {V.cert.lam}, modes = {V.r}, states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "ctlti-lyapunov" then
      match verifyCTLyapunovJson contents with
      | .ok V =>
        let alpha := toString V.cert.alpha
        let factor : Fin V.n → ℚ := fun i => V.Pinv i i
        report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
          ("alpha", alpha),
          ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
          (s!"  (exponentially stable: V(x(t)) ≤ exp(-2 alpha t) V(x(0)), alpha = {alpha}; " ++
            s!"each state x_i(t)^2 ≤ c_i exp(-2 alpha t) V(x(0)), c = {perStateText factor}; " ++
            s!"states = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "sos-lyapunov" then
      match verifySOSLyapunovJson contents with
      | .ok W =>
        let alpha := toString W.cert.alpha
        let eps := toString W.cert.eps
        let verdict := if W.cert.alpha > 0 then "exponentially-stable" else "bounded"
        report true [("kind", kind), ("verdict", verdict), ("states", W.n), ("alpha", alpha),
          ("epsilon", eps), ("gramSizes", toJson [W.m₁, W.m₂])]
          (s!"  ({verdict}: V(x(t)) ≤ exp(-2 alpha t) V(x(0)) and each state " ++
            s!"x_i(t)^2 ≤ exp(-2 alpha t) V(x(0)) / epsilon, alpha = {alpha}, " ++
            s!"epsilon = {eps}; polynomial V with {W.cert.V.length} terms; " ++
            s!"states = {W.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "sos-region" then
      match verifySOSRegionJson contents with
      | .ok W =>
        let alpha := toString W.cert.alpha
        let eps := toString W.cert.eps
        let level := toString W.cert.level
        let verdict := if W.cert.alpha > 0 then "exponentially-stable-in-region"
          else "bounded-in-region"
        report true [("kind", kind), ("verdict", verdict), ("states", W.n), ("alpha", alpha),
          ("epsilon", eps), ("level", level), ("gramSizes", toJson [W.m₁, W.m₂, W.m₃])]
          (s!"  ({verdict}: every motion that starts with V(x(0)) < {level} stays there, " ++
            s!"V(x(t)) ≤ exp(-2 alpha t) V(x(0)) and x_i(t)^2 ≤ exp(-2 alpha t) V(x(0)) / " ++
            s!"epsilon, alpha = {alpha}, epsilon = {eps}; states = {W.n}; nothing is claimed " ++
            "outside the region)")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dt-sos-lyapunov" then
      match verifyDTSOSJson contents with
      | .ok W =>
        let rho := toString W.cert.rho
        let eps := toString W.cert.eps
        let global : Bool := W.m₃ == 0
        let level := toString W.cert.level
        let base := if W.cert.rho < 1 then "exponentially-stable" else "bounded"
        let verdict := if global then base else base ++ "-in-region"
        let start := if global then "every motion" else
          s!"every motion that starts with V(x[0]) ≤ {level} stays there and"
        let fields : List (String × Json) := [("kind", kind), ("verdict", verdict),
          ("states", W.n), ("rho", rho), ("epsilon", eps),
          ("gramSizes", toJson [W.m₁, W.m₂, W.m₃])]
        report true (if global then fields else fields ++ [("level", toJson level)])
          (s!"  ({verdict}: {start} obeys V(x[k]) ≤ rho^k V(x[0]) and " ++
            s!"x_i[k]^2 ≤ rho^k V(x[0]) / epsilon, rho = {rho}, epsilon = {eps}; " ++
            s!"states = {W.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "truss-design" then
      match verifyDesignJson contents with
      | .ok V =>
        let γ := toString V.params.factor
        let law := s!"{V.law.name} v{V.law.version}"
        report true [("kind", kind), ("verdict", "design-ok"), ("nodes", V.truss.n),
          ("dim", V.truss.d), ("elements", V.truss.mesh.numElements), ("bucklingFactor", γ),
          ("bucklingLaw", law)]
          (s!"  (design ok: equilibrium, member strength and buckling law {law} " ++
            s!"(factor {γ}) verified; nodes = {V.truss.n}, elements = {V.truss.mesh.numElements})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dc-power-flow" then
      match verifyDCPowerFlowJson contents with
      | .ok V =>
        let ps := toString V.state.slackInjection
        let verdict := if V.n1 || V.genN1 then "n-1-secure" else "secure"
        report true [("kind", kind), ("verdict", verdict), ("buses", V.n),
          ("lines", V.grid.graph.numEdges), ("slackInjection", ps)]
          (s!"  ({verdict}: DC power flow exact, every line within its limit" ++
            (if V.n1 then ", and within its emergency limit after any single line outage"
              else "") ++
            (if V.genN1 then ", and after any single generator outage with redispatch"
              else "") ++
            s!"; slack injection = {ps}; buses = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "vibration-frequency" then
      match verifyFrequencyJson contents with
      | .ok V =>
        let lam := toString V.cert.lam
        let fmin := Float.sqrt (Float.ofInt V.cert.lam.num / Float.ofNat V.cert.lam.den) /
          (2 * piFloat)
        let upper := V.upper.map toString
        let fmax := V.upper.map fun μ =>
          Float.sqrt (Float.ofInt μ.num / Float.ofNat μ.den) / (2 * piFloat)
        report true ([("kind", toJson kind), ("verdict", toJson "frequency-bound"),
          ("dofs", toJson V.n), ("lambda", toJson lam)] ++
          (upper.map fun u => [("upper", toJson u)]).getD [])
          (s!"  (every natural frequency satisfies ω² ≥ {lam}, i.e. f ≥ {fmin} Hz" ++
            (match upper, fmax with
              | some u, some f => s!"; Rayleigh bracket ω₁² ≤ {u}, i.e. f₁ ≤ {f} Hz"
              | _, _ => "") ++
            s!" (floating-point display); dofs = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "cash-flow" then
      match verifyCashFlowJson contents with
      | .ok V =>
        let verdict := if V.bracket.isSome then "irr-bracketed" else "npv"
        let npvS := V.rate.map fun r => toString (Englib.npv r V.cf)
        let brS := V.bracket.map fun (lo, hi) => s!"[{lo}, {hi}]"
        report true ([("kind", toJson kind), ("verdict", toJson verdict),
          ("periods", toJson V.n), ("conventional", toJson V.conventional)] ++
          (npvS.map fun v => [("npv", toJson v)]).getD [] ++
          (brS.map fun b => [("irrBracket", toJson b)]).getD [])
          (s!"  ({verdict}:" ++
            (match V.rate, npvS with
              | some r, some v => s!" NPV at {r} = {v} (exact);" | _, _ => "") ++
            (match brS with
              | some b => s!" an IRR lies in {b}" ++
                (if V.conventional then " and is unique (conventional cash flows);" else ";")
              | none => "") ++
            s!" periods = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "k-eff-bounds" then
      match verifyKEffJson contents with
      | .ok V =>
        let verdict := if V.hi < 1 then "subcritical" else
          if 1 < V.lo then "supercritical" else "k-bounded"
        report true [("kind", kind), ("verdict", verdict), ("unknowns", V.n),
          ("lower", toString V.lo), ("upper", toString V.hi)]
          s!"  ({verdict}: {V.lo} ≤ k ≤ {V.hi} for the discrete model; unknowns = {V.n})"
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "k-eff-validation" then
      match verifyValidationJson contents with
      | .ok V =>
        let n := V.code.benchmarks.length
        let evidence := ["in range, the code errs no more than on the benchmarks",
          "the margin is sufficient"]
        report true [("kind", kind), ("verdict", "validated-subcritical"), ("benchmarks", n),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (subcritical, in the range of {n} benchmarks; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "core-cooling" then
      match verifyCoolingJson contents with
      | .ok V =>
        let evidence := V.regulation.evidence.map fun r => s!"{r.identifier} {r.clause}"
        report true [("kind", kind), ("verdict", "within-limits"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (within the limits of {V.regulation.country.code} {V.regulation.name}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "steam-generator" then
      match verifySteamGeneratorJson contents with
      | .ok V =>
        let evidence := ["in range, the model and its conductance are right"]
        report true [("kind", kind), ("verdict", "enough-heat"), ("tests", V.tests.length),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (enough heat, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pump" then
      match verifyPumpJson contents with
      | .ok V =>
        let evidence := ["the head falls with the flow, and the pipes ask for more",
          "the errors of the two curves at the ends of the bracket",
          "the suction head required and the efficiency are bounds in the bracket"]
        report true [("kind", kind), ("verdict", "operating-point-ok"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (flow between {V.pump.lo} and {V.pump.hi}, in the range of " ++
            s!"{V.tests.length} tests; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "heat-exchanger" then
      match verifyHeatExchangerJson contents with
      | .ok V =>
        let evidence := ["the conductance is at least the stated one, dirt included",
          "steady state, constant properties, no loss, no boiling"]
        report true [("kind", kind), ("verdict", "enough-heat"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (at least {V.needed} of heat, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "fatigue" then
      match verifyFatigueJson contents with
      | .ok V =>
        let evidence := ["the curve is a safe one for this part (welds, corrosion, mean stress)",
          "the history contains every load", "the damage rule (Palmgren-Miner) and its limit"]
        report true [("kind", kind), ("verdict", "damage-within-limit"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (damage within {V.limit}, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "drift" then
      match verifyDriftJson contents with
      | .ok V =>
        let evidence :=
          ["the real machine follows the model, matrix tolerance and disturbances included",
          "nothing is claimed between two steps"]
        report true [("kind", kind), ("verdict", "drift-bounded"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.n} states never go beyond their limits; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "footing" then
      match verifyFootingJson contents with
      | .ok V =>
        let evidence := ["the allowed pressure comes from a soil study (it is an input here)",
          "stiffness of the layers, and loads"]
        report true [("kind", kind), ("verdict", "footing-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.n} layers; {footingAdvice V.footing}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "heat-loss" then
      match verifyHeatLossJson contents with
      | .ok V =>
        let evidence := ["conductivities, joints and air changes",
          "coldest outside temperature"]
        report true [("kind", kind), ("verdict", "heating-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (loss within {V.house.heating}, {V.house.walls.length} parts; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "flash" then
      match verifyFlashJson contents with
      | .ok V =>
        let evidence := ["equilibrium numbers at this temperature and pressure"]
        report true [("kind", kind), ("verdict", "share-in-bracket"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (share of vapour in [{V.feed.lo}, {V.feed.hi}]; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "storage" then
      match verifyStorageJson contents with
      | .ok V =>
        let evidence := ["there is at least as much sun and at most as much demand as forecast",
          "efficiencies of the battery"]
        report true [("kind", kind), ("verdict", "demand-met"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (demand met in {V.plant.hours.length} steps; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "tolerance" then
      match verifyToleranceJson contents with
      | .ok V =>
        let evidence := ["every part is within its tolerance"]
        report true [("kind", kind), ("verdict", "sum-within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (sum within [{V.stack.low}, {V.stack.high}], {V.n} parts; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "concrete-section" then
      match verifyConcreteSectionJson contents with
      | .ok V =>
        let evidence :=
          ["strengths and numbers of the concrete block", "shear, cracks and deflection"]
        report true [("kind", kind), ("verdict", "section-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (moment {V.data.moment} carried, steel yields first; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "flow-network-balance" then
      match verifyFlowBalanceJson contents with
      | .ok V =>
        let evidence := ["the parts, lines and flows were read correctly from the diagram or \
            model (the extraction step)",
          "the flows come from a process or air-flow calculation (not checked here)",
          "the relief loads and capacities come from the relief study (not checked here)",
          "the relief path is checked as joined lines, not as a direction of flow"]
        let vessels := (List.finRange V.N.n).countP fun i => V.N.vessel i
        report true [("kind", kind), ("verdict", "balanced-relieved"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.N.n} parts, {V.N.g.numEdges} lines: balanced at every part, every flow " ++
            s!"within its line; {vessels} vessels, each with a relief path and enough relief " ++
            s!"capacity; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "logic-schematic" then
      match verifyLogicSchematicJson contents with
      | .ok V =>
        let tableNote := if V.complete then "the table lists every input and state, so \
            the schematic does exactly what it says"
          else "the table rows checked are those given; the table does not list every input"
        let timingNote := match V.timing with
          | some t => match t.holdCheck with
            | some _ => "clock skew and glitches are not checked; the gate delays come from \
                the data sheets"
            | none => "hold times are not checked (no shortest delays given); clock skew and \
                glitches are not checked; the gate delays come from the data sheets"
          | none => "timing is not checked (no timing data)"
        let evidence := ["the gates and nets were read correctly from the schematic (the \
            extraction step)", timingNote, "voltage levels and loading are not checked",
          tableNote]
        let fan := match V.maxFanout with
          | some m => s!"fan-out at most {m}"
          | none => "fan-out not checked"
        let tim := match V.timing with
          | some t => s!", latest flip-flop input at {showDec t.worst 3} for a period of " ++
              s!"{showDec t.period 3} and set-up {showDec t.setup 3}" ++
              (match t.holdCheck with
                | some hd => s!", earliest change at {showDec hd.first 3} for a hold of " ++
                    s!"{showDec hd.hold 3}"
                | none => "")
          | none => ""
        report true [("kind", kind), ("verdict", "driven-loop-free-table-holds"),
          ("rows", toJson V.rows.length), ("complete", toJson V.complete),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.C.gates.length} gates, {V.C.nFF} flip-flops: one driver per net, no " ++
            s!"loop without a flip-flop, {fan}, {V.rows.length} table rows hold" ++
            s!"{if V.complete then " (complete)" else ""}{tim}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "logic-equivalence" then
      match verifyLogicEquivalenceJson contents with
      | .ok (.inl V) =>
        let evidence := ["the two netlists were read correctly from the designs (the \
            extraction step)",
          "the flip-flops of the two netlists are matched as given",
          "timing, voltage levels and loading are not checked"]
        report true [("kind", kind), ("verdict", "equivalent"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.L.gates.length} and {V.R.gates.length} gates, {V.L.nIn} inputs, " ++
            s!"{V.L.nFF} flip-flops: the same outputs and next state for every input and " ++
            s!"state, by a checked SAT proof of {V.proof.size} steps; " ++
            s!"evidence still needed: {evidence})")
      | .ok (.inr V) =>
        let evidence := ["the two netlists were read correctly from the designs (the \
            extraction step)",
          "the flip-flops really start in the reset values given",
          "timing, voltage levels and loading are not checked"]
        report true [("kind", kind), ("verdict", "equivalent after reset"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.L.gates.length} and {V.R.gates.length} gates, {V.L.nFF} and " ++
            s!"{V.R.nFF} flip-flops: the same outputs at every clock step after reset, for " ++
            s!"every input sequence, by k-induction with k = {V.k}" ++
            (if V.inv.isEmpty then "" else s!" and an invariant of {V.inv.length} clauses") ++
            s!" (checked SAT proofs of " ++
            s!"{V.pb.size} and {V.ps.size} steps); evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "logic-property" then
      match verifyLogicPropertyJson contents with
      | .ok V =>
        let evidence := ["the netlist was read correctly from the design (the extraction \
            step)",
          "the properties say what the design must do (its specification)",
          "timing, voltage levels and loading are not checked"]
        let count (m : ℕ) (one many : String) := if m = 1 then s!"1 {one}" else s!"{m} {many}"
        let props := if V.props.isEmpty then "" else
          s!"{count V.props.length "property is" "properties are"} 1 at every clock step \
            after reset, for every input sequence (k-induction of depth {V.k}, checked SAT \
            proofs)"
        let covers := if V.covers.isEmpty then "" else
          s!"{if V.props.isEmpty then "" else "; "}\
            {count V.covers.length "cover is" "covers are"} reached"
        report true [("kind", kind), ("verdict", "properties hold"),
          ("evidenceNeeded", toJson evidence)]
          s!"  ({V.C.gates.length} gates, {V.C.nFF} flip-flops: {props}{covers}; evidence \
            still needed: {evidence})"
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "logic-arithmetic" then
      match verifyLogicArithmeticJson contents with
      | .ok V =>
        let evidence := ["the netlist was read correctly from the design (the extraction \
            step)",
          "the formula says what the design should do (its specification)",
          "timing, voltage levels and loading are not checked"]
        let modText := if V.M = 0 then "exactly"
          else if Netlist.Arith.exactOk V.lhs V.rhs V.M then
            s!"exactly (it holds modulo {V.M}, and the two sides always differ by less than \
              that)"
          else s!"modulo {V.M}"
        report true [("kind", kind), ("verdict", "computes the formula"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.C.gates.length} gates, {V.C.nIn} inputs: the formula holds {modText} " ++
            s!"for every input, by algebra; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "feature-control" then
      match verifyFeatureControlJson contents with
      | .ok V =>
        let review := if V.reviewed then "the certificate says it was checked against the \
            standard; Englib did not check that" else "it is NOT checked against the standard"
        let evidence := ["the frames and datums were read correctly from the drawing (the \
            extraction step)",
          s!"the rule set \"{V.ruleName}\" comes from {V.sources.toList}; {review}",
          "the tolerance values, modifiers and datum construction are not checked"]
        report true [("kind", kind), ("verdict", "frames-follow-rules"),
          ("rules", toJson V.ruleName), ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.D.frames.length} frames, {V.D.nDatum} datums: every frame follows the " ++
            s!"rule set; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "model-references" then
      match verifyModelRefsJson contents with
      | .ok V =>
        let evidence := ["the elements and references were read correctly from the model \
            (the extraction step)",
          "a load path exists; its strength is not checked (that is the structural analysis)",
          "boxes that touch do not prove that the shapes inside them touch; a refusal for \
            boxes that do not touch is certain (see also the clash kind)"]
        let structural := (List.range V.M.n).countP fun k => V.M.struct k
        report true [("kind", kind), ("verdict", "references-hold-load-paths"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.M.n} elements: every reference holds; {structural} structural elements, " ++
            s!"each with a load path to a foundation; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "circuit-topology" then
      match verifyTopoJson contents with
      | .ok V =>
        let evidence := ["the parts and cables were read correctly from the diagram or model \
            (the extraction step)",
          "the design currents of the loads, and the ratings of the cables and devices (for \
            the way each cable is laid)",
          "the devices trip fast enough on overload and short circuit (not checked here)",
          "loops that are meant to be there (ring mains) are not covered"]
        report true [("kind", kind), ("verdict", "fed-protected-within-rating"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.N.n} parts: every load fed and behind a protective device, no loop, " ++
            s!"every cable and device within its rating; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dimension-chain" then
      match verifyDimChainJson contents with
      | .ok V =>
        let evidence := ["the features and dimensions were read correctly from the drawing or \
            model (the extraction step)",
          "the limits (requirements) are the right ones for what the part must do",
          "only one direction: angles, form and position tolerances and statistical stack-up \
            are not checked",
          "the part is made within its tolerances (inspection)"]
        report true [("kind", kind), ("verdict", "dimensioned"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.C.n} features, each placed exactly once from the datum; " ++
            s!"{V.refs.length} reference dimensions add up; {V.reqs.length} limits met in the " ++
            s!"worst case; evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "schedule" then
      match verifyScheduleJson contents with
      | .ok V =>
        let evidence := ["durations, and enough workers and machines"]
        report true [("kind", kind), ("verdict", "shortest-plan"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (shortest plan: {V.finish}, {V.n} tasks; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "floating" then
      match verifyFloatingJson contents with
      | .ok V =>
        let evidence := ["masses and their position", "calm water, fixed cargo"]
        report true [("kind", kind), ("verdict", "stable"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (stable up to the tilt {V.barge.tilt}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "cable" then
      match verifyCableJson contents with
      | .ok V =>
        let evidence := ["loads and strength", "wind, temperature and anchors"]
        report true [("kind", kind), ("verdict", "cable-ok"), ("evidenceNeeded", toJson evidence)]
          (s!"  (span {showShort V.data.span}; \
            {(fun (f, xs) => adviseOk f xs V.data.sag true "sag") (cableModel V.data)}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "storeys" then
      match verifyStoreysJson contents with
      | .ok V =>
        let evidence := ["side forces from a standard", "stiffness and strength"]
        report true [("kind", kind), ("verdict", "storeys-ok"), ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.data.floors} floors; {storeysAdvice V.data}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "logic" then
      match verifyLogicJson contents with
      | .ok V =>
        let evidence := ["the circuits are the ones built", "delays"]
        report true [("kind", kind), ("verdict", "same-outputs"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.data.inputs} inputs; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "amplifier" then
      match verifyAmplifierJson contents with
      | .ok V =>
        let evidence := ["gain and resistances", "frequency and noise"]
        report true [("kind", kind), ("verdict", "gain-within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (gain within [{V.data.low}, {V.data.high}]; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "queue" then
      match verifyQueueJson contents with
      | .ok V =>
        let evidence := ["rates, random arrivals and services"]
        report true [("kind", kind), ("verdict", "few-lost"), ("evidenceNeeded", toJson evidence)]
          (s!"  (share lost at most {V.data.lost}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "sampling" then
      match verifySamplingJson contents with
      | .ok V =>
        let evidence := ["parts are independent, the batch is large"]
        report true [("kind", kind), ("verdict", "risks-within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (sample {V.data.size}, {V.data.allowed} bad allowed; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "dosing" then
      match verifyDosingJson contents with
      | .ok V =>
        let evidence := ["share kept, measured on people", "medical judgement"]
        report true [("kind", kind), ("verdict", "dosing-ok"), ("evidenceNeeded", toJson evidence)]
          (s!"  (between {V.data.low} and {V.data.high}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "ac-grid" then
      match verifyACGridJson contents with
      | .ok V =>
        let evidence :=
          ["impedances, powers and limits", "stability and protections"]
        report true [("kind", kind), ("verdict", "grid-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.n} buses, powers within {V.data.tolerance}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "spring" then
      match verifySpringJson contents with
      | .ok V =>
        let evidence :=
          ["allowed stress and correction factor", "repeated loads"]
        report true [("kind", kind), ("verdict", "spring-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (force up to {showShort V.data.force}; {springAdvice V.data}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "joint-group" then
      match verifyJointGroupJson contents with
      | .ok V =>
        let evidence :=
          ["load and allowed stress", "a rigid plate"]
        report true [("kind", kind), ("verdict", "joint-ok"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.n} pieces, stress at most {V.allowed}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pid" then
      match verifyPIDJson contents with
      | .ok V =>
        let evidence :=
          ["model of the plant", "delays, limits and noise"]
        report true [("kind", kind), ("verdict", "stable"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (mass from {V.data.massLow} to {V.data.massHigh}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "chemical-equilibrium" then
      match verifyChemicalEquilibriumJson contents with
      | .ok V =>
        let evidence :=
          ["equilibrium constant", "ideal mixture"]
        report true [("kind", kind), ("verdict", "inside-bracket"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (extent within [{V.data.lo}, {V.data.hi}]; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "column" then
      match verifyColumnJson contents with
      | .ok V =>
        let evidence :=
          ["volatility", "efficiency of real stages"]
        report true [("kind", kind), ("verdict", "enough-stages"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.data.stages} ideal stages; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "braking" then
      match verifyBrakingJson contents with
      | .ok V =>
        let evidence := ["grip, reaction time and speed"]
        report true [("kind", kind), ("verdict", "stops"), ("evidenceNeeded", toJson evidence)]
          (s!"  (stops within {showShort V.data.distance}; \
            {(fun (f, xs) => adviseOk f xs V.data.distance true "stopping distance")
              (brakingModel V.data)}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pipe-loss" then
      match verifyPipeLossJson contents with
      | .ok V =>
        let evidence := ["in range, the friction factor is at most the stated one",
          "steady flow in a full round pipe; bends and valves are counted elsewhere"]
        report true [("kind", kind), ("verdict", "loss-allowed"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (in the range of {V.tests.length} tests; \
            {(fun (f, xs) => adviseOk f xs V.pipe.allowed true "head loss")
              (pipeLossModel V.pipe)}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "circuit" then
      match verifyElectricCircuitJson contents with
      | .ok V =>
        let evidence := ["linear parts in steady state, at one frequency",
          "resistances, reactances and sources are the right ones",
          "the limits (peak values) are the right ones"]
        report true [("kind", kind), ("verdict", "within-limits"), ("nodes", V.n),
          ("branches", V.circuit.graph.numEdges), ("evidenceNeeded", toJson evidence)]
          (s!"  ({V.circuit.graph.numEdges} currents and {V.n} voltages within the limits; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "beam" then
      match verifyBeamJson contents with
      | .ok V =>
        let evidence := ["small elastic deflections, straight beam of constant section",
          "the loads and limits are the right ones",
          "shear, sideways and local buckling, and supports are checked elsewhere"]
        report true [("kind", kind), ("verdict", "within-limits"),
          ("evidenceNeeded", toJson evidence)]
          (s!"  ({profileNote contents V.design}{beamAdvice V.design}; evidence still needed: \
            {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "frame" then
      match verifyFrameJson contents with
      | .ok V =>
        let evidence := ["ductile members and joints (static theorem), or an elastic state",
          "the loads and strengths are the right ones",
          "buckling, deflections and second-order effects are checked elsewhere"]
        report true [("kind", kind), ("verdict", "balanced-and-strong"),
          ("nodes", V.n), ("members", V.m), ("evidenceNeeded", toJson evidence)]
          (s!"  (equilibrium and strength of {V.m} members; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "containment" then
      match verifyContainmentJson contents with
      | .ok V =>
        let evidence := ["in range, the model does not underestimate the pressure",
          "steam mass and temperature are the largest possible"]
        report true [("kind", kind), ("verdict", "within-design-pressure"),
          ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
          (s!"  (within the design pressure, in the range of {V.tests.length} tests; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "nuclear-steel" then
      match verifySteelJson contents with
      | .ok V =>
        let evidence := ["the steel is in the scope of the rule", "the measured properties"]
        report true [("kind", kind), ("verdict", "complies"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (complies with {V.regulation.country.code} {V.regulation.name}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "main-circuit" then
      match verifyCircuitJson contents with
      | .ok V =>
        let evidence :=
          [s!"{V.regulation.remainingRef.identifier} {V.regulation.remainingRef.clause}"]
        report true [("kind", kind), ("verdict", "within-limits"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("evidenceNeeded", toJson evidence)]
          (s!"  (within the limits of {V.regulation.country.code} {V.regulation.name}; " ++
            s!"evidence still needed: {evidence})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "worker-dose" then
      match verifyWorkerDoseJson contents with
      | .ok V =>
        let reading := match V.reading with
          | .calendarMonths => "calendar-months"
          | .anyDay => "any-day"
        let months := V.totals.wholeBody.length
        let evidence := if V.unborn.isSome then
          V.regulation.evidence.map (·.clause) else []
        report true [("kind", kind), ("verdict", "within-limits"),
          ("country", V.regulation.country.code), ("law", V.regulation.name),
          ("reading", reading), ("months", months), ("evidenceNeeded", toJson evidence)]
          (s!"  (within the limits of {V.regulation.country.code} " ++
            s!"{V.regulation.name}, reading {reading}, for the recorded doses; " ++
            s!"evidence still needed: {evidence}; months = {months})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "static-equilibrium" then
      match verifyEquilibriumJson contents with
      | .ok V =>
        report true [("kind", kind), ("verdict", "balanced"), ("wrenches", V.n),
          ("forceTolerance", toString V.τF), ("momentTolerance", toString V.τM)]
          (s!"  (balanced: |ΣF| ≤ {V.τF} and |ΣM_O| ≤ {V.τM} per axis, hence about any point " ++
            s!"with the propagated tolerance; wrenches = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "vibration-decay" then
      match verifyDecayJson contents with
      | .ok V =>
        let al := toString V.cert.alpha
        report true [("kind", kind), ("verdict", "decays"), ("dofs", V.n), ("alpha", al)]
          (s!"  (decays: every free vibration decays at least like exp(-{al} t); " ++
            s!"dofs = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "forced-vibration" then
      match verifyForcedJson contents with
      | .ok V =>
        let om := toString V.cert.Ω
        report true [("kind", kind), ("verdict", "amplitude-ok"), ("dofs", V.n), ("omega", om)]
          (s!"  (amplitude ok: exact steady-state response at Ω = {om}, every displacement " ++
            s!"within its limit at all times; dofs = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "pipe-network" then
      match verifyPipeNetworkJson contents with
      | .ok V =>
        let tol := toString V.tol
        let supply := toString (∑ i, V.state.supply i)
        let law := s!"{V.law.name} {V.law.version}"
        report true [("kind", kind), ("verdict", "steady-state"), ("nodes", V.n),
          ("pipes", V.net.graph.numEdges), ("tolerance", tol), ("supply", supply),
          ("law", law)]
          (s!"  (steady state: continuity exact, energy within {tol} per pipe " ++
            s!"(head-loss law {law}); total supply = total demand = {supply}; nodes = {V.n})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind == "truss-stability" then
      match verifyStabilityJson contents with
      | .ok (.stable V) =>
        let verdict := if V.determinate then "determinate" else "stable"
        report true [("kind", kind), ("verdict", verdict), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          (s!"  ({verdict}: carries every load; nodes = {V.n}, dim = {V.d}, " ++
            s!"elements = {V.mesh.numElements})")
      | .ok (.mechanism V) =>
        report true [("kind", kind), ("verdict", "mechanism"), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          (s!"  (mechanism: some load cannot be carried; nodes = {V.n}, dim = {V.d}, " ++
            s!"elements = {V.mesh.numElements})")
      | .error e =>
        failed := true
        report false [("kind", kind), ("error", e)] s!": {e}"
    else if kind != "truss-equilibrium" then
      failed := true
      report false [("kind", kind), ("error", s!"unknown certificate kind {kind}")]
        s!": unknown certificate kind {kind}"
    else
      match verifyJson contents with
      | .ok V =>
        report true [("kind", "truss-equilibrium"), ("nodes", V.n), ("dim", V.d),
          ("elements", V.mesh.numElements)]
          s!"  (nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
      | .error e =>
        failed := true
        report false [("kind", "truss-equilibrium"), ("error", e)] s!": {e}"
  return if failed then 1 else 0

end Englib.Cert.Check
