/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Registry
public import Englib.Cert.Driver

/-!
# `englib-check`: command-line certificate checker

The native program (`lake build englib-check`, `CheckCert.lean`), or the same code in Lean's
interpreter from a built checkout:

```
englib-check [--json | --report] CERT.json [CERT.json ...]
scripts/englib-check [--json | --report] CERT.json [CERT.json ...]
englib-check --version
```

`Englib.Cert.Driver` does the work. `scripts/build_checker.py` builds the same program with a few
kinds only (`docs/custom-checker.md`): the generated list of all kinds is then not used.

Like every checker module, this one imports no Mathlib and no `Lean` (`scripts/light.py`), so the
native program is small; the theorems behind each verdict are in the `Meaning` modules.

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
networks report `"verdict": "steady-state"` or `"pressure-ok"`, `"nodes"`, `"pipes"`,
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
`{"file": ..., "ok": false, "error": "...", "outcome": ...}`, the outcome `"not-proved"` when the
certificate's evidence does not prove its claim but better evidence may (`notProvedPrefix`), and
`"refused"` otherwise (a malformed certificate, or a claim found false); in a custom build,
`"kind-not-in-build"` for a kind it leaves out.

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

/-- Check the certificate files named in `args` and print one verdict per file. Returns the exit
status: `0` all verified, `1` at least one rejected, `2` usage or I/O error. -/
def run (args : List String) : IO UInt32 := Driver.run allKinds args

end Englib.Cert.Check
