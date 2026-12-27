/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Laminate.Defs

/-!
# Certificates: a laminate of thin plies under forces and moments (JSON)

A `laminate` certificate claims that no ply of a laminate fails, for every load in given ranges, by
classical laminate theory and a criterion for the first failure:

```json
{ "kind": "laminate", "criterion": "tsai-wu",
  "materials": [{"name": "carbon", "e1": 140000, "e2": 10000, "g12": 5000, "nu12": "3/10",
    "xt": 1500, "xc": 1200, "yt": 50, "yc": 250, "s": 70, "f12": 0}],
  "plies": [{"material": "carbon", "thickness": "1/8", "direction": [1, 0]}],
  "forces": [[100, 200], [0, 0], [0, 0]], "moments": [[0, 0], [0, 0], [0, 0]] }
```

The plies go from the lower face up. `direction` holds the cosine and the sine of the angle of the
fibres, exactly on the unit circle (a producer finds one as near as wanted to any angle).

## Main definitions

* `Cert.LaminateLit`, `Cert.VerifiedLaminate`, `Cert.verifyLaminateJson`.

## Main statements

* `Cert.VerifiedLaminate.holds`, `Cert.VerifiedLaminate.exists_unique_balanced`,
  `Cert.VerifiedLaminate.exists_inRange` (in `Englib.Cert.Materials.Laminate.Meaning`).

## Tags

certificate, JSON, composite, laminate, Tsai-Wu, maximum stress, first ply failure
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Laminate

/-- Raw (untrusted) material of a ply. -/
structure PlyMaterialLit where
  /-- Name. -/
  name : String
  /-- Modulus along the fibres. -/
  e1 : RatLit
  /-- Modulus across the fibres. -/
  e2 : RatLit
  /-- Shear modulus. -/
  g12 : RatLit
  /-- Poisson's ratio: contraction across the fibres for a pull along them. -/
  nu12 : RatLit
  /-- Strength in tension along the fibres. -/
  xt : RatLit
  /-- Strength in compression along the fibres. -/
  xc : RatLit
  /-- Strength in tension across the fibres. -/
  yt : RatLit
  /-- Strength in compression across the fibres. -/
  yc : RatLit
  /-- Strength in shear. -/
  s : RatLit
  /-- The interaction `F₁₂` of Tsai–Wu. -/
  f12 : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) ply. -/
structure PlyLit where
  /-- Name of its material. -/
  material : String
  /-- Thickness. -/
  thickness : RatLit
  /-- Cosine and sine of the angle of the fibres with the axis `x`. -/
  direction : Array RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `laminate` certificate. -/
structure LaminateLit where
  /-- Must be `"laminate"`. -/
  kind : String
  /-- `"max-stress"` or `"tsai-wu"`. -/
  criterion : String
  /-- The materials. -/
  materials : Array PlyMaterialLit
  /-- The plies, from the lower face up. -/
  plies : Array PlyLit
  /-- The ranges of the forces `Nx, Ny, Nxy` for a unit of width. -/
  forces : Array (Array RatLit)
  /-- The ranges of the moments `Mx, My, Mxy` for a unit of width. -/
  moments : Array (Array RatLit)
  /-- Name of the part (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `laminate` certificate. -/
structure VerifiedLaminate where
  /-- The plies, the criterion and the ranges of the loads. -/
  data : Data
  /-- **Proof** of the test. -/
  ok : data.Check
  /-- The names of the materials of the plies. -/
  names : List String

/-- The columns that invert the stiffness, by elimination (untrusted: the test checks them). -/
def columnsOf6 (l : List (Layer Rat)) : Array (Pair Rat) :=
  let K : Array (Array Rat) := (Array.range 6).map fun i =>
    (Array.range 6).map fun j => (loads l (unit j)).get i
  match invertQ? K with
  | none => #[]
  | some S => (Array.range 6).map fun j => Pair.of fun i => (S.getD i #[]).getD j 0

/-- The angle of a ply in degrees, for messages only. -/
def plyAngle (L : Layer Rat) : String :=
  let f (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den
  let a := Float.atan2 (f L.s) (f L.c) * 180 / piFloat
  s!"{showShort (mkRat (Float.round (a * 100)).toInt64.toInt 100)}°"

/-- The ply and the face with the greatest value of the criterion: the value, the number of the ply,
whether it is the upper face, and the ends of the loads (`true`: the greatest). -/
def worstPly (d : Data) : Rat × Nat × Bool × List Bool :=
  (d.plies.zipIdx).foldl (fun a (p, i) =>
    let lo := d.facePeak p p.1.z1
    let hi := d.facePeak p p.1.z2
    let b := if lo.1 < hi.1 then (hi.1, i, true, hi.2) else (lo.1, i, false, lo.2)
    if a.1 < b.1 then b else a) (-1, 0, false, [])

/-- The names of the loads. -/
def loadNames : List String := ["Nx", "Ny", "Nxy", "Mx", "My", "Mxy"]

/-- The worst ply in words. -/
def worstText (d : Data) (names : List String) : String :=
  let (v, i, up, ends) := worstPly d
  let L := (d.layers[i]?).map plyAngle |>.getD ""
  let at_ := (loadNames.zip (ends.zipIdx)).map fun (n, b, j) =>
    s!"{n} {showShort (if b then (d.load.get j).hi else (d.load.get j).lo)}"
  s!"{showShortUp v} in ply {i} ({names.getD i ""}, {L}) at its \
    {if up then "upper" else "lower"} face, under {", ".intercalate at_}"

/-- The strengths of a material. -/
def strengthOf (m : PlyMaterialLit) : Strength Rat :=
  ⟨m.xt.toRat, m.xc.toRat, m.yt.toRat, m.yc.toRat, m.s.toRat, (m.f12.map (·.toRat)).getD 0⟩

/-- Validate a raw `laminate` certificate. -/
def verifyLaminate (c : LaminateLit) : Except String VerifiedLaminate := do
  unless c.kind = "laminate" do throw s!"kind: expected \"laminate\", got \"{c.kind}\""
  let tsaiWu ← match c.criterion with
    | "max-stress" => pure false
    | "tsai-wu" => pure true
    | t => throw s!"criterion: \"max-stress\" or \"tsai-wu\", got \"{t}\""
  let names := c.materials.toList.map (·.name)
  unless names.eraseDups.length = names.length do throw "materials: a name is given twice"
  let crit : Crit := if tsaiWu then .tsaiWu else .maxStress
  for m in c.materials, i in [0:c.materials.size] do
    checkVector s!"materials[{i}]" #[m.e1, m.e2, m.g12, m.nu12, m.xt, m.xc, m.yt, m.yc, m.s] 9
    for (n, q) in [("e1", m.e1), ("e2", m.e2), ("g12", m.g12), ("xt", m.xt), ("xc", m.xc),
        ("yt", m.yt), ("yc", m.yc), ("s", m.s)] do
      unless 0 < q.toRat do throw s!"materials[{i}].{n}: a number above 0 expected"
    unless m.nu12.toRat ^ 2 * m.e2.toRat < m.e1.toRat do
      throw s!"materials[{i}].nu12: nu12² e2 must be below e1, or the material would give back \
        more energy than it takes"
    match m.f12 with
    | none => if tsaiWu then throw s!"materials[{i}].f12: required for the criterion \"tsai-wu\" \
        (0 for no interaction)"
    | some f =>
      unless tsaiWu do throw s!"materials[{i}].f12: only for the criterion \"tsai-wu\""
      checkVector s!"materials[{i}].f12" #[f] 1
      unless Crit.tsaiWu.Valid (strengthOf m) do
        throw s!"materials[{i}].f12: f12² xt xc yt yc must be below 1, or the criterion would \
          admit stresses without bound"
  unless 0 < c.plies.size do throw "plies: at least one ply"
  let mut total : Rat := 0
  for p in c.plies, i in [0:c.plies.size] do
    checkVector s!"plies[{i}].thickness" #[p.thickness] 1
    unless 0 < p.thickness.toRat do throw s!"plies[{i}].thickness: a number above 0 expected"
    total := total + p.thickness.toRat
  let mut z := -total / 2
  let mut plies : List (Layer Rat × Strength Rat) := []
  for p in c.plies, i in [0:c.plies.size] do
    let some m := c.materials.find? (·.name == p.material)
      | throw s!"plies[{i}].material: \"{p.material}\" is not in materials"
    checkVector s!"plies[{i}].direction" p.direction 2
    let (co, si) := (vecEntry p.direction 0, vecEntry p.direction 1)
    unless co ^ 2 + si ^ 2 = 1 do
      throw s!"plies[{i}].direction: the squares of the cosine and the sine must add up to exactly \
        1, got {showShort (co ^ 2 + si ^ 2)}"
    let r := m.e1.toRat - m.nu12.toRat ^ 2 * m.e2.toRat
    let q22 := m.e1.toRat * m.e2.toRat / r
    let z2 := z + p.thickness.toRat
    plies := (⟨co, si, m.e1.toRat ^ 2 / r, m.nu12.toRat * q22, q22, m.g12.toRat, z, z2⟩,
      strengthOf m) :: plies
    z := z2
  let stack := plies.reverse
  checkMatrix "forces" c.forces 3 2
  checkMatrix "moments" c.moments 3 2
  let range (i : Nat) : Interval Rat :=
    let a := if i < 3 then c.forces else c.moments
    ⟨entry a (i % 3) 0, entry a (i % 3) 1⟩
  for i in [0:6] do
    unless (range i).lo ≤ (range i).hi do
      throw s!"{if i < 3 then "forces" else "moments"}[{i % 3}]: the least value is above the \
        greatest"
  let d : Data := ⟨stack, crit, Pair.of range, columnsOf6 (stack.map (·.1))⟩
  let used := c.plies.toList.map (·.material)
  if h : d.Check then pure ⟨d, h, used⟩
  else if 1 < (worstPly d).1 then
    throw s!"the criterion reaches {worstText d used}: above 1, the ply fails"
  else throw "internal: laminate"

/-- `verifyLaminate` of a certificate's JSON value. -/
def verifyLaminateOfJson (j : Json) : Except String VerifiedLaminate := do
  let c ← fromJson? (α := LaminateLit) j
  verifyLaminate c

/-- Parse a JSON string and `verifyLaminate` it. -/
def verifyLaminateJson (s : String) : Except String VerifiedLaminate := do
  let j ← Json.parse s
  verifyLaminateOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsLaminate

open Englib.Run Englib.Cert Englib.Laminate

/-- Checks `laminate` certificates. -/
def checkLaminate : KindCheck := .json fun j => do
  let V ← verifyLaminateOfJson j
  let d := V.data
  let what := match d.crit with
    | .maxStress => "greatest stress over strength"
    | .tsaiWu => "Tsai–Wu value"
  pure ("within-limits",
    s!"  ({d.plies.length} plies, every load in its range; {what} at most {worstText d V.names}; ",
    ["the stiffnesses and strengths of the plies, as made and in their environment",
      "thin plies, perfectly bonded, linear and elastic, without stress from cure, temperature or \
        moisture",
      "the forces and moments; free edges, holes, peeling and buckling are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "laminate", check := checkLaminate }]

end Englib.Cert.Kinds.MaterialsLaminate
