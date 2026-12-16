/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Beam.Design
public import Englib.Civil.Steel.Profiles

/-!
# Beam certificates (JSON)

A `beam` certificate claims that the bending stress and the deflection of a straight beam
stay within the given limits. In consistent units (for example N and mm):

```json
{ "kind": "beam", "support": "simple", "span": {}, "uniform": {}, "point": {},
  "modulus": {}, "inertia": {}, "fibre": {}, "stress": {}, "deflection": {} }
```

A steel beam may be named by its profile instead: `"profile": "IPE 240"` or `"HEB 300"`
(then leave out `inertia` and `fibre`; they come from the catalogs `Profiles.ipe`, `hea`,
`heb`, in mm, so give the other values in N and mm). A beam that fails then gets the lightest
profile of its series that passes, and one that passes is told of a lighter one that would also
pass. Either way, a lighter profile of another series is named if there is one.

## Main definitions

* `Cert.BeamLit`, `Cert.VerifiedBeam`, `Cert.verifyBeamJson`.

## Main statements

* `Cert.VerifiedBeam.simple`, `Cert.VerifiedBeam.cantilever`: the limits hold along the beam.

## Implementation notes

The file states no result of the solver: the checker computes the bounds itself.

## Tags

certificate, beam, bending, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) beam certificate. -/
structure BeamLit where
  /-- Must be `"beam"`. -/
  kind : String
  /-- `"simple"` or `"cantilever"`. -/
  support : String
  /-- Span. -/
  span : RatLit
  /-- Uniform load per unit length. -/
  uniform : RatLit
  /-- Point load, at mid span or at the free end. -/
  point : RatLit
  /-- Young's modulus. -/
  modulus : RatLit
  /-- Second moment of area (leave out with a `profile`). -/
  inertia : Option RatLit := none
  /-- Distance from the axis to the farthest fibre (leave out with a `profile`). -/
  fibre : Option RatLit := none
  /-- A catalog profile such as `IPE 240` (mm), instead of `inertia` and `fibre`. -/
  profile : Option String := none
  /-- Largest allowed stress. -/
  stress : RatLit
  /-- Largest allowed deflection. -/
  deflection : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified beam certificate. -/
structure VerifiedBeam where
  /-- The beam. -/
  design : Beam.Design
  /-- **Proof** of the check. -/
  ok : design.Check

/-- Beam on two supports: the limits hold on the half span. -/
theorem VerifiedBeam.simple (V : VerifiedBeam) (hs : V.design.support = .simple)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.SimpleHalf (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span / 2)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.simple_ok V.ok hs hb h0 hx hy

/-- Cantilever: the limits hold on the whole span. -/
theorem VerifiedBeam.cantilever (V : VerifiedBeam) (hs : V.design.support = .cantilever)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.Cantilever (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.cantilever_ok V.ok hs hb h0 hx hy

/-- The stress and the deflection of the beam as functions of span, loads and moment of
inertia, and those inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def beamModels (d : Beam.Design) : (Array ℚ → ℚ) × (Array ℚ → ℚ) × Array (String × ℚ) :=
  let e (xs : Array ℚ) : Beam.Design := ⟨d.support, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0,
    d.modulus, xs.getD 3 0, d.fibre, d.stress, d.deflection⟩
  (fun xs => (e xs).maxMoment * d.fibre / (xs.getD 3 0),
    fun xs => (e xs).maxDeflection / (d.modulus * xs.getD 3 0),
    #[("span", d.span), ("spread load", d.uniform), ("point load", d.point),
      ("moment of inertia", d.inertia)])

/-- Margins and sensitivity of a beam that passes, for the stress and for the deflection. -/
def beamAdvice (d : Beam.Design) : String :=
  let (fs, fd, xs) := beamModels d
  s!"{adviseOk fs xs d.stress true "stress"}. {adviseOk fd xs d.deflection true "deflection"}"

/-- The beam with the section of a catalog profile (mm). -/
def withSection (d : Beam.Design) (s : Profiles.Section) : Beam.Design :=
  { d with inertia := s.iy, fibre := s.h / 2 }

/-- Whether a beam passes both checks. -/
def beamPasses (d : Beam.Design) : Bool :=
  decide (d.maxMoment * d.fibre ≤ d.stress * d.inertia) &&
    decide (d.maxDeflection ≤ d.deflection * (d.modulus * d.inertia))

/-- The lightest profile of a catalog with which the beam passes, if any. -/
def lightestIn (cat : Catalog Profiles.Section) (d : Beam.Design) :
    Option (String × Profiles.Section) :=
  cat.firstOk fun s => beamPasses (withSection d s)

/-- The lightest profile of any series with which the beam passes, if any. -/
def lightestAny (d : Beam.Design) : Option (String × Profiles.Section) :=
  (Profiles.allSeries.filterMap fun (_, c) => lightestIn c d).foldl (fun b x => match b with
    | some y => if x.2.mass < y.2.mass then some x else some y
    | none => some x) none

/-- A lighter profile of another series than `best` (mass `m`), in words, or nothing. -/
def otherSeriesText (d : Beam.Design) (m : ℚ) (own : String) : String :=
  match lightestAny d with
  | some (n, s) =>
    if s.mass < m && !(Profiles.seriesOf? n).any (·.ref.name == own) then
      s!"; lighter in another series: {n} ({showShort s.mass} kg/m)"
    else ""
  | none => ""

/-- Validate a raw beam certificate. -/
def verifyBeam (c : BeamLit) : Except String VerifiedBeam := do
  unless c.kind = "beam" do throw s!"kind: expected \"beam\", got \"{c.kind}\""
  checkVector "data" #[c.span, c.uniform, c.point, c.modulus, c.stress, c.deflection] 6
  -- the section: from the catalog, or given
  let (inertia, fibre) ← match c.profile, c.inertia, c.fibre with
    | some p, none, none => match Profiles.find? p with
      | some s => pure (s.iy, s.h / 2)
      | none => throw s!"profile: \"{p}\" is not in the catalogs (IPE 80 to IPE 600, \
          HEA 100 to HEA 1000, HEB 100 to HEB 1000; written like \"IPE 240\")"
    | some _, _, _ => throw "profile: give either a profile or inertia and fibre, not both"
    | none, some i, some f =>
      checkVector "data" #[i, f] 2
      pure (i.toRat, f.toRat)
    | none, _, _ => throw "inertia, fibre: give both, or a profile such as \"IPE 240\""
  let support ← match c.support with
    | "simple" => pure Beam.Support.simple
    | "cantilever" => pure Beam.Support.cantilever
    | s => throw s!"support: expected \"simple\" or \"cantilever\", got \"{s}\""
  let d : Beam.Design :=
    ⟨support, c.span.toRat, c.uniform.toRat, c.point.toRat, c.modulus.toRat, inertia,
      fibre, c.stress.toRat, c.deflection.toRat⟩
  -- with a profile, the lightest one that passes replaces the one-input fix
  let fix (other : String) : String := match c.profile.bind Profiles.seriesOf? with
    | some cat => match lightestIn cat d with
      | some (n, s) => s!". Fix: use {n} ({showShort s.mass} kg/m)\
          {otherSeriesText d s.mass cat.ref.name}"
      | none => match lightestAny d with
        | some (n, s) => s!". No {cat.ref.name} profile is strong and stiff enough. Fix: use \
            {n} ({showShort s.mass} kg/m)"
        | none => ". No IPE, HEA or HEB profile is strong and stiff enough: use a built-up \
            section, or shorten the span"
    | none => other
  if hs : d.Sound then
    if h1 : d.maxMoment * d.fibre ≤ d.stress * d.inertia then
      if h2 : d.maxDeflection ≤ d.deflection * (d.modulus * d.inertia) then
        pure ⟨d, hs, h1, h2⟩
      else
        let v := d.maxDeflection / (d.modulus * d.inertia)
        throw s!"the beam may bend {showShort v}, more than the limit {showShort d.deflection}\
          {beyondText v d.deflection}{fix ("." ++ (fun (_, f, xs) =>
            adviseFail f xs d.deflection true) (beamModels d))}"
    else
      let v := d.maxMoment * d.fibre / d.inertia
      throw s!"the stress may reach {showShort v}, more than the limit {showShort d.stress}\
        {beyondText v d.stress}{fix ("." ++ (fun (f, _, xs) => adviseFail f xs d.stress true)
          (beamModels d))}"
  else throw ("data: span, modulus, inertia and fibre must be positive, " ++
    "loads must not be negative")

/-- For a beam named by its profile: the profile, and a lighter one that also passes, if any. -/
def profileNote (contents : String) (d : Beam.Design) : String :=
  match (Json.parse contents >>= fromJson? (α := BeamLit)).toOption.bind (·.profile) with
  | none => ""
  | some p =>
    let mass := ((Profiles.find? p).map (·.mass)).getD 0
    match Profiles.seriesOf? p with
    | none => s!"{p}; "
    | some cat =>
      let other := otherSeriesText d mass cat.ref.name
      match lightestIn cat d with
      | some (n, s) =>
        if s.mass < mass then
          s!"{p}; a lighter profile that also passes: {n} ({showShort s.mass} kg/m instead of \
            {showShort mass}){other}; "
        else s!"{p}, the lightest {cat.ref.name} that passes{other}; "
      | none => s!"{p}{other}; "

/-- Parse a JSON string and `verifyBeam` it. -/
def verifyBeamJson (s : String) : Except String VerifiedBeam := do
  let j ← Json.parse s
  let c ← fromJson? (α := BeamLit) j
  verifyBeam c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilBeamDesign

open Englib.Run Englib.Cert

/-- Checks `beam` certificates. -/
def checkBeam : KindCheck := .custom fun kind contents report => do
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
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "beam", check := checkBeam }]

end Englib.Cert.Kinds.CivilBeamDesign
