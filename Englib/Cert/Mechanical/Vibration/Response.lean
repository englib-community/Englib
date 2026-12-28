/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Vibration.Response.Search
public import Englib.Cert.Core.Modes

/-!
# Certificates: vibrations within limits over a whole band of frequencies

```json
{ "kind": "frequency-response",
  "M": [[...]], "C": [[...]], "K": [[...]],
  "uncertain": [ {"name": "mount", "lo": 900, "hi": 1100, "K": [[...]]} ],
  "band": [5, 50], "unit": "Hz",
  "loads": [ {"name": "engine", "force": [...]} ],
  "outputs": [ {"name": "seat", "acceleration": [...], "limit": 0.5} ] }
```

The machine is `M ẍ + C ẋ + K x = f(t)`. Each uncertain value `p`, between `lo` and `hi`, adds
`p K₁` to the stiffness (and `p C₁`, `p M₁` to the damping and the mass). With the reference motion
`s(t) = cos(ω t)`, a load is `force · s + velocity · s' + acceleration · s''`; an output is
`displacement · x + velocity · x' + acceleration · x''`, and its amplitude must not exceed `limit`.
Each load acts alone.

The certificate holds the question only: the checker searches the proof itself
(`Englib.Mechanical.Vibration.Response.Search`), and every step of it is checked with exact
fractions. When an output goes over its limit, the checker says at which frequency.

## Main definitions

* `Cert.FrequencyResponseLit`, `Cert.VerifiedFrequencyResponse`,
  `Cert.verifyFrequencyResponseJson`.

## Main statements

* `Cert.VerifiedFrequencyResponse.within` (in `Meaning`): **at every frequency of the band and for
  every value of the uncertain parts, each load has exactly one steady motion, and every output
  stays within its limit at all times**.
* `Cert.VerifiedFrequencyResponse.settles` (in `Meaning`): any other motion under the same load
  differs from the steady one by a free vibration whose energy never grows.

## Tags

certificate, JSON, vibration, frequency response, resonance, band, transmissibility
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One uncertain value and what one unit of it adds to the matrices. -/
structure UncertainPartLit where
  /-- Its name. -/
  name : String
  /-- Lowest value. -/
  lo : RatLit
  /-- Highest value. -/
  hi : RatLit
  /-- Added mass per unit. -/
  M : Option (Array (Array RatLit)) := none
  /-- Added damping per unit. -/
  C : Option (Array (Array RatLit)) := none
  /-- Added stiffness per unit. -/
  K : Option (Array (Array RatLit)) := none
  deriving FromJson

/-- One harmonic load. -/
structure HarmonicLoadLit where
  /-- Its name. -/
  name : String
  /-- Load per unit of the reference motion `s = cos(ω t)`. -/
  force : Option (Array RatLit) := none
  /-- Load per unit of `s'`. -/
  velocity : Option (Array RatLit) := none
  /-- Load per unit of `s''`. -/
  acceleration : Option (Array RatLit) := none
  deriving FromJson

/-- One output and its limit. -/
structure ResponseOutputLit where
  /-- Its name. -/
  name : String
  /-- Factors of the displacements. -/
  displacement : Option (Array RatLit) := none
  /-- Factors of the velocities. -/
  velocity : Option (Array RatLit) := none
  /-- Factors of the accelerations. -/
  acceleration : Option (Array RatLit) := none
  /-- The amplitude must not exceed this. -/
  limit : RatLit
  deriving FromJson

/-- Raw (untrusted) certificate. -/
structure FrequencyResponseLit where
  /-- Must be `"frequency-response"`. -/
  kind : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Damping matrix. -/
  C : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Uncertain values. -/
  uncertain : Option (Array UncertainPartLit) := none
  /-- Lowest and highest frequency. -/
  band : Array RatLit
  /-- `"rad/s"`, `"Hz"` or `"rpm"`. -/
  unit : String
  /-- The loads. -/
  loads : Array HarmonicLoadLit
  /-- The outputs. -/
  outputs : Array ResponseOutputLit
  /-- The checker may cut the band into at most this many boxes. -/
  pieces : Option Nat := none
  deriving FromJson

/-- Boxes allowed when the certificate does not say. -/
def defaultPieces : Nat := 20000

/-- The unit of a frequency. -/
inductive FreqUnit where
  /-- Radians per second. -/
  | rad
  /-- Turns per second. -/
  | hertz
  /-- Turns per minute. -/
  | rpm
  deriving DecidableEq

namespace FreqUnit

/-- Read a unit. -/
def ofString? : String → Option FreqUnit
  | "rad/s" => some rad
  | "Hz" => some hertz
  | "rpm" => some rpm
  | _ => none

/-- Its name. -/
def name : FreqUnit → String
  | rad => "rad/s"
  | hertz => "Hz"
  | rpm => "rpm"

/-- A fraction at or below the number of rad/s in one unit. -/
def factorLo : FreqUnit → Rat
  | rad => 1
  | hertz => 2 * TrigBounds.piLo
  | rpm => 2 * TrigBounds.piLo / 60

/-- A fraction at or above the number of rad/s in one unit. -/
def factorHi : FreqUnit → Rat
  | rad => 1
  | hertz => 2 * TrigBounds.piHi
  | rpm => 2 * TrigBounds.piHi / 60

end FreqUnit

/-- Binary places of the ends of the band, which are rounded outward. -/
def bandPlaces : Nat := 40

/-- `x` rounded down to `bandPlaces` binary places. -/
def bandDown (x : Rat) : Rat := (x * 2 ^ bandPlaces).floor / 2 ^ bandPlaces

/-- `x` rounded up to `bandPlaces` binary places. -/
def bandUp (x : Rat) : Rat := -bandDown (-x)

/-- The matrix equals its transpose. -/
def symOk {n : Nat} (A : Fin n → Fin n → Rat) : Bool := decide (MatQ.Same (MatQ.transpose A) A)

/-- The matrix is positive semidefinite (`LDLᵀ` with exact fractions, computed here). -/
def psdOk {n : Nat} (A : Fin n → Fin n → Rat) : Bool :=
  let (l, d) := ldlCompute n fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  decide (MatQ.PSDCert A (fun i j => (l.getD i #[]).getD j 0) fun i => d.getD i 0)

/-- `A + Aᵀ`. -/
def twiceSym {n : Nat} (A : Fin n → Fin n → Rat) : Fin n → Fin n → Rat := fun i j => A i j + A j i

/-- What an uncertain value adds is symmetric in mass and stiffness, and adds no negative mass,
damping or stiffness. -/
def partOk {n : Nat} (A : Response.Part n) : Bool :=
  symOk A.M && symOk A.K && psdOk A.M && psdOk (twiceSym A.C) && psdOk A.K

/-- The machine at the lowest uncertain values has a positive definite mass, a stiffness that is
nowhere negative, and a damping that never gives energy. -/
def baseOk {n : Nat} (A : Response.Part n) : Bool :=
  symOk A.M && symOk A.K && ldlOk A.M && psdOk (twiceSym A.C) && psdOk A.K

/-- A verified certificate. -/
structure VerifiedFrequencyResponse where
  /-- Number of coordinates. -/
  n : Nat
  /-- The machine, its loads and outputs. -/
  S : Response.System n
  /-- The unit of the band. -/
  unit : FreqUnit
  /-- Lowest frequency, in `unit`. -/
  lo : Rat
  /-- Highest frequency, in `unit`. -/
  hi : Rat
  /-- The ranges of the uncertain values. -/
  ps : List (Interval Rat)
  /-- The band in rad/s, rounded outward. -/
  om : Interval Rat
  /-- **Proof**: the band is not empty and starts at 0 or above. -/
  hBand : 0 ≤ lo ∧ lo ≤ hi
  /-- **Proof**: `om` holds the band. -/
  hOm : om.lo ≤ unit.factorLo * lo ∧ unit.factorHi * hi ≤ om.hi
  /-- **Proof**: one range for each uncertain value, none empty. -/
  hPs : S.parts.length = ps.length ∧ ∀ I ∈ ps, I.lo ≤ I.hi
  /-- **Proof**: there are coordinates, loads and outputs, and every limit is above 0. -/
  hSome : 0 < n ∧ S.loads ≠ [] ∧ S.outs ≠ [] ∧ ∀ o ∈ S.outs, 0 < o.limit
  /-- **Proof**: masses, stiffnesses and dampings are possible ones. -/
  hBase : baseOk (S.base.combine S.parts (ps.map (·.lo))) = true
  /-- **Proof**: so is what each uncertain value adds. -/
  hParts : ∀ A ∈ S.parts, partOk A = true
  /-- The numbers of `S`, made whole by a common factor. -/
  Z : Response.ZSystem n
  /-- **Proof**: they are the numbers of `S`. -/
  hZ : Z.ok S = true
  /-- **Proof**: the whole band is covered by boxes that pass the check. -/
  covered : Response.Covered S Z ⟨om, ps⟩
  /-- Names of the loads (for the report). -/
  loadNames : List String
  /-- Names of the outputs (for the report). -/
  outNames : List String
  /-- Boxes used (for the report). -/
  boxes : Nat
  /-- The largest amplitude seen, compared with its limit (for the report). -/
  peak : Response.Peak

/-- A frequency for a message, from rad/s to the unit of the certificate. -/
def FreqUnit.show (u : FreqUnit) (om : Rat) : String :=
  s!"{showShort (om / ((u.factorLo + u.factorHi) / 2))} {u.name}"

/-- An amplitude in floating point, for a message. -/
def showFloat (x : Float) : String := showShort (Approx.round 24 x)

/-- One point of the response in words. -/
def responsePeakText (u : FreqUnit) (loads outs unames : List String) (p : Response.Peak) :
    String :=
  let values := (unames.zip p.ps).map fun e => s!", {e.1} = {showShort e.2}"
  s!"output \"{outs.getD p.out ""}\" under load \"{loads.getD p.load ""}\" reaches \
    {showFloat p.amp} at {u.show p.om}{"".intercalate values}"

/-- A matrix that may be left out. -/
def optMatrix (name : String) (n : Nat) (a : Option (Array (Array RatLit))) :
    Except String (Fin n → Fin n → Rat) := do
  match a with
  | none => return fun _ _ => 0
  | some a => do
    checkMatrix name a n n
    return fun i j => entry a i j

/-- A vector that may be left out. -/
def optVector (name : String) (n : Nat) (a : Option (Array RatLit)) :
    Except String (Fin n → Rat) := do
  match a with
  | none => return fun _ => 0
  | some a => do
    checkVector name a n
    return fun i => vecEntry a i

/-- The names are given and all different. -/
def checkNames (what : String) (l : List String) : Except String Unit := do
  if l.any (· == "") then throw s!"{what}: a name is empty"
  unless decide l.Nodup do throw s!"{what}: a name is given twice"

/-- Validate a raw `frequency-response` certificate. -/
def verifyFrequencyResponse (c : FrequencyResponseLit) :
    Except String VerifiedFrequencyResponse := do
  unless c.kind = "frequency-response" do
    throw s!"kind: expected \"frequency-response\", got \"{c.kind}\""
  let n := c.M.size
  if n = 0 then throw "M: empty matrix"
  let base : Response.Part n :=
    ⟨← optMatrix "M" n c.M, ← optMatrix "C" n c.C, ← optMatrix "K" n c.K⟩
  let mut parts : List (Response.Part n) := []
  let mut ps : List (Interval Rat) := []
  let us := c.uncertain.getD #[]
  let unames := us.toList.map (·.name)
  checkNames "uncertain" unames
  for u in us do
    checkVector s!"uncertain value {u.name}" #[u.lo, u.hi] 2
    unless decide (u.lo.toRat ≤ u.hi.toRat) do
      throw s!"uncertain value {u.name}: lo is above hi"
    if u.M.isNone && u.C.isNone && u.K.isNone then
      throw s!"uncertain value {u.name}: give what it adds to M, C or K"
    let A : Response.Part n := ⟨← optMatrix s!"{u.name}: M" n u.M,
      ← optMatrix s!"{u.name}: C" n u.C, ← optMatrix s!"{u.name}: K" n u.K⟩
    unless partOk A do
      throw s!"uncertain value {u.name}: what one unit adds to M, C and K must be symmetric \
        (for C, its symmetric part) and without negative directions (positive semidefinite); \
        choose the value so that a larger one adds mass, damping or stiffness"
    parts := parts ++ [A]
    ps := ps ++ [⟨u.lo.toRat, u.hi.toRat⟩]
  let low := base.combine parts (ps.map (·.lo))
  let atLow := if ps.isEmpty then "" else " with every uncertain value at its lowest"
  unless symOk low.M do throw "M is not symmetric"
  unless symOk low.K do throw "K is not symmetric"
  unless ldlOk low.M do
    throw s!"M is not positive definite{atLow}: some motion would have no mass, or a negative one"
  unless psdOk low.K do throw s!"K is not positive semidefinite{atLow}: a negative stiffness"
  unless psdOk (twiceSym low.C) do
    throw s!"C gives energy to some motion{atLow}: its symmetric part must be positive \
      semidefinite, or the steady motion may never be reached"
  let some unit := FreqUnit.ofString? c.unit
    | throw s!"unit: expected \"rad/s\", \"Hz\" or \"rpm\", got \"{c.unit}\""
  checkVector "band" c.band 2
  let lo := vecEntry c.band 0
  let hi := vecEntry c.band 1
  unless decide (0 ≤ lo ∧ lo ≤ hi) do throw "band: need 0 ≤ low ≤ high"
  let om : Interval Rat := ⟨bandDown (unit.factorLo * lo), bandUp (unit.factorHi * hi)⟩
  let mut loads : List (Response.Load n) := []
  for l in c.loads do
    if l.force.isNone && l.velocity.isNone && l.acceleration.isNone then
      throw s!"load {l.name}: give force, velocity or acceleration"
    loads := loads ++ [⟨← optVector s!"load {l.name}: force" n l.force,
      ← optVector s!"load {l.name}: velocity" n l.velocity,
      ← optVector s!"load {l.name}: acceleration" n l.acceleration⟩]
  let mut outs : List (Response.Output n) := []
  for o in c.outputs do
    if o.displacement.isNone && o.velocity.isNone && o.acceleration.isNone then
      throw s!"output {o.name}: give displacement, velocity or acceleration"
    checkVector s!"output {o.name}: limit" #[o.limit] 1
    unless decide (0 < o.limit.toRat) do throw s!"output {o.name}: the limit must be above 0"
    outs := outs ++ [⟨← optVector s!"output {o.name}: displacement" n o.displacement,
      ← optVector s!"output {o.name}: velocity" n o.velocity,
      ← optVector s!"output {o.name}: acceleration" n o.acceleration, o.limit.toRat⟩]
  if loads.isEmpty then throw "loads: give at least one load"
  if outs.isEmpty then throw "outputs: give at least one output"
  let loadNames := c.loads.toList.map (·.name)
  let outNames := c.outputs.toList.map (·.name)
  checkNames "loads" loadNames
  checkNames "outputs" outNames
  let S : Response.System n := ⟨base, parts, loads, outs⟩
  let Z := S.whole
  if h : (0 ≤ lo ∧ lo ≤ hi) ∧ (om.lo ≤ unit.factorLo * lo ∧ unit.factorHi * hi ≤ om.hi) ∧
      (S.parts.length = ps.length ∧ ∀ I ∈ ps, I.lo ≤ I.hi) ∧
      (0 < n ∧ S.loads ≠ [] ∧ S.outs ≠ [] ∧ ∀ o ∈ S.outs, 0 < o.limit) ∧
      baseOk (S.base.combine S.parts (ps.map (·.lo))) = true ∧
      (∀ A ∈ S.parts, partOk A = true) ∧ Z.ok S = true then
    let pieces := c.pieces.getD defaultPieces
    match Response.search S Z ⟨om, ps⟩ pieces with
    | .ok f =>
      return ⟨n, S, unit, lo, hi, ps, om, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, Z, h.2.2.2.2.2.2, f.ok, loadNames, outNames, pieces - f.left, f.peak⟩
    | .error (.over p) =>
      let limit := (S.outs.map (·.limit)).getD p.out 0
      throw s!"{responsePeakText unit loadNames outNames unames p}, above its limit \
        {showShort limit}"
    | .error (.budget b p) =>
      let near := match p with
        | some p => s!"; in the middle, {responsePeakText unit loadNames outNames unames p}"
        | none => ""
      throw (notProved s!"the search stopped between {unit.show b.om.lo} and {unit.show b.om.hi} \
        after {pieces} boxes{near}. The largest amplitude is very near a limit, or a mode there \
        has almost no damping: raise the limit a little, allow more \"pieces\", or narrow the \
        uncertain ranges")
  else
    throw "the check failed"

/-- `verifyFrequencyResponse` of a certificate's JSON value. -/
def verifyFrequencyResponseOfJson (j : Json) : Except String VerifiedFrequencyResponse := do
  let c ← fromJson? (α := FrequencyResponseLit) j
  verifyFrequencyResponse c

/-- Parse a JSON string and `verifyFrequencyResponse` it. -/
def verifyFrequencyResponseJson (s : String) : Except String VerifiedFrequencyResponse := do
  let j ← Json.parse s
  verifyFrequencyResponseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalVibrationResponse

open Englib.Run Englib.Cert

/-- Checks `frequency-response` certificates. -/
def checkFrequencyResponse : KindCheck := .json fun j => do
  let V ← verifyFrequencyResponseOfJson j
  let p := V.peak
  let out := V.outNames.getD p.out ""
  let limit := (V.S.outs.map (·.limit)).getD p.out 0
  pure ("response-within-limits",
    s!"  (every output within its limit at every frequency from {showDec V.lo 6} to \
      {showDecUp V.hi 6} {V.unit.name}{if V.ps.isEmpty then "" else
        " and for every value of the uncertain parts"}; closest seen: \"{out}\" with \
      {showFloat p.amp} of {showShort limit} at {V.unit.show p.om}; {V.n} coordinates, \
      {V.boxes} boxes); ",
    ["M, C and K are the right model of the machine (linear, viscous damping)",
      "each load acts alone and at one frequency at a time",
      "the start of the motion is not covered: only the steady motion is within the limits"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "frequency-response", check := checkFrequencyResponse }]

end Englib.Cert.Kinds.MechanicalVibrationResponse
