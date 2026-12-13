/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Registry
public import Englib.Cert.Practice.Requirements
public import Englib.Cert.Civil.Truss.Equilibrium
public import Englib.Cert.Fields
public import Englib.Cert.Sha256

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

/-- The kind's result, when it is reported by a verdict, a message and the evidence
still needed (the kinds a requirements certificate may point to). -/
def simpleKind (kind contents : String) : Option SimpleResult :=
  match (allKinds.find? (·.kind == kind)).map (·.check) with
  | some (KindCheck.simple f) => some (f contents)
  | _ => none

/-- The help text. -/
def usage : String :=
  "usage: englib-check [--json | --report] CERT.json [CERT.json ...]\n\n" ++
  "  --json:   one JSON line per certificate\n" ++
  "  --report: the same, plus the SHA-256 of the file, the Englib version and commit, and the\n" ++
  "            Lean function and type (its proofs) the verdict rests on\n\n" ++
  "Checks Englib truss certificates (exact rationals):\n" ++
  "  kind = truss-equilibrium (default): nodal equilibrium of a claimed solution\n" ++
  String.join (allKinds.map (·.help)) ++
  "Exit status: 0 = all verified, 1 = some rejected, 2 = usage/IO error.\n\n" ++
  "A verified certificate means the stated model is mathematically consistent\n" ++
  "(first-order, pin-jointed, exact coordinates; exact linear model). " ++
  "It is NOT a statement that a real structure is safe. See DISCLAIMER.md."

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
  let failed ← IO.mkRef false
  for path in files do
    let contents ← try IO.FS.readFile path catch e => do
      IO.eprintln s!"englib-check: cannot read {path}: {e}"
      return 2
    let report : Report := fun ok fields text => do
      unless ok do failed.set true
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
        report false [("kind", kind), ("error", e)] s!": {e}"
    else match (allKinds.find? (·.kind == kind)).map (·.check) with
    | some (KindCheck.simple f) =>
      match f contents with
      | .ok (verdict, msg, evidence) =>
        report true [("kind", kind), ("verdict", verdict),
          ("evidenceNeeded", toJson evidence)]
          (msg ++ s!"evidence still needed: {evidence})")
      | .error e =>
        report false [("kind", kind), ("error", e)] s!": {e}"
    | some (KindCheck.custom f) => f kind contents report
    | none =>
      if kind != "truss-equilibrium" then
        report false [("kind", kind), ("error", s!"unknown certificate kind {kind}")]
          s!": unknown certificate kind {kind}"
      else
        match verifyJson contents with
        | .ok V =>
          report true [("kind", "truss-equilibrium"), ("nodes", V.n), ("dim", V.d),
            ("elements", V.mesh.numElements)]
            s!"  (nodes = {V.n}, dim = {V.d}, elements = {V.mesh.numElements})"
        | .error e =>
          report false [("kind", "truss-equilibrium"), ("error", e)] s!": {e}"
  return if (← failed.get) then 1 else 0

end Englib.Cert.Check
