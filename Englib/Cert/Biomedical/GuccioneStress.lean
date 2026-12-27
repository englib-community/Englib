/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Guccione.Defs

/-!
# Guccione law stress certificates (JSON)

A `guccione-stress` certificate gives, at material points, the deformation gradient `F` (in
fibre coordinates, `e₁` along the fibres) and the passive second Piola–Kirchhoff stress `S`
computed by a cardiac mechanics code for the Guccione law (`Englib.Biomedical.Guccione`; the law
of the benchmark of Land et al., Proc. R. Soc. A 471 (2015) 20150641), optionally the strain
energy `W`. The checker computes `E = (Fᵀ F − I) / 2`, `Q` and `C e^Q B_ij E_ij` itself, with
proved bounds of the exponential, adds the active tension `T_a` to the fibre component when one
is given (`T = T_p + T_a f fᵀ`, Land et al. 2015, Eq. (2.13)), and checks every claimed
component within `tolerance`. It is a unit test of the material routine, the part of a
mechanics code where a factor of 2 on the shear terms is easy to get wrong.

A `guccione-uniaxial` certificate gives the nominal fibre stress (force per reference area) a
code computes for a block stretched by `λ` along its fibres, lateral faces free. For an
incompressible material the answer is exact and closed-form (`Guccione.nominal_eq`):
`λ C e^Q (b_f E₁₁ − b_t E₂₂/λ³) + λ T_a`. It is the first test of a mechanics code, and it
measures the error of a quasi-incompressible (penalty) formulation.

```json
{ "kind": "guccione-stress",
  "material": {"C": {...}, "bf": {...}, "bt": {...}, "bfs": {...}},
  "tolerance": {...},
  "points": [ { "F": [[...], [...], [...]], "S": [[...], [...], [...]], "W": {...} } ] }
```

## Main definitions

* `Cert.GuccioneLit`, `Cert.VerifiedGuccione`, `Cert.verifyGuccioneJson`.
* `Cert.GuccioneUniaxialLit`, `Cert.VerifiedGuccioneUniaxial`,
  `Cert.verifyGuccioneUniaxialJson`.

## Main statements

In `Englib.Cert.Biomedical.GuccioneStress.Meaning`: every claimed `S_ij` is within the
tolerance of `∂W/∂E_ij` (plus the active tension), every claimed `W` within the tolerance of
`W`, and every claimed uniaxial stress within the tolerance of the exact one.

## Tags

certificate, JSON, cardiac mechanics, Guccione law, constitutive law, code verification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Guccione

/-- A material point, read. -/
structure GuccionePoint where
  /-- Deformation gradient, fibre coordinates. -/
  F : M3
  /-- Claimed passive second Piola–Kirchhoff stress. -/
  S : M3
  /-- Claimed strain energy, if any. -/
  W : Option Rat

/-- A point passes: every `S_ij`, and `W` if given, within the tolerance. -/
def PointOk (P : Params) (Ta tol : Rat) (p : GuccionePoint) : Prop :=
  StressOk P Ta p.F p.S tol ∧
    ∀ w ∈ p.W.toList, w - tol ≤ energyLo P (strain p.F) ∧ energyHi P (strain p.F) ≤ w + tol

instance (P : Params) (Ta tol : Rat) (p : GuccionePoint) : Decidable (PointOk P Ta tol p) := by
  unfold PointOk; infer_instance

/-- The parameters in JSON. -/
structure GuccioneMaterialLit where
  /-- `C` (stress units). -/
  C : RatLit
  /-- `b_f`. -/
  bf : RatLit
  /-- `b_t`. -/
  bt : RatLit
  /-- `b_fs`. -/
  bfs : RatLit
  deriving FromJson, ToJson, Repr

/-- A point in JSON. -/
structure GuccionePointLit where
  /-- Deformation gradient, rows. -/
  F : Array (Array RatLit)
  /-- Claimed stress, rows. -/
  S : Array (Array RatLit)
  /-- Claimed strain energy. -/
  W : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `guccione-stress` certificate. -/
structure GuccioneLit where
  /-- Must be `"guccione-stress"`. -/
  kind : String
  /-- The parameters of the law. -/
  material : GuccioneMaterialLit
  /-- Active tension `T_a` along the fibres (Land et al. 2015, Eq. (2.13)); none: passive. -/
  activeTension : Option RatLit := none
  /-- Largest accepted difference, in stress units. -/
  tolerance : RatLit
  /-- The material points. -/
  points : Array GuccionePointLit
  /-- The code (for the report). -/
  solver : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `guccione-stress` certificate. -/
structure VerifiedGuccione where
  /-- Parameters. -/
  P : Params
  /-- Active tension (`0`: passive). -/
  Ta : Rat
  /-- Tolerance. -/
  tol : Rat
  /-- The points. -/
  points : List GuccionePoint
  /-- `C ≥ 0`. -/
  hC : 0 ≤ P.C
  /-- **Proof** that every point passes. -/
  ok : ∀ p ∈ points, PointOk P Ta tol p
  /-- **Proof** that every deformation is possible: `J = det F > 0`. -/
  possible : ∀ p ∈ points, 0 < det p.F

/-- Read a 3 × 3 matrix. -/
def readM3 (what : String) (rows : Array (Array RatLit)) : Except String M3 := do
  unless rows.size = 3 ∧ rows.all (·.size = 3) do throw s!"{what}: must be 3 × 3"
  for r in rows do checkVector what r 3
  let m := rows.map fun r => r.map RatLit.toRat
  pure fun i j => (m.getD i #[]).getD j 0

/-- Validate a raw `guccione-stress` certificate. -/
def verifyGuccione (cert : GuccioneLit) : Except String VerifiedGuccione := do
  unless cert.kind = "guccione-stress" do
    throw s!"kind: expected \"guccione-stress\", got \"{cert.kind}\""
  let m := cert.material
  checkVector "material" #[m.C, m.bf, m.bt, m.bfs] 4
  checkVector "tolerance" #[cert.tolerance] 1
  let P : Params := ⟨m.C.toRat, m.bf.toRat, m.bt.toRat, m.bfs.toRat⟩
  let tol := cert.tolerance.toRat
  if let some t := cert.activeTension then checkVector "activeTension" #[t] 1
  let Ta := (cert.activeTension.map RatLit.toRat).getD 0
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  unless decide (0 ≤ P.C) do throw "material.C: must be nonnegative"
  if cert.points.isEmpty then throw "points: none given"
  let mut pts : List GuccionePoint := []
  for p in cert.points, k in [0:cert.points.size] do
    let F ← readM3 s!"points[{k}].F" p.F
    let S ← readM3 s!"points[{k}].S" p.S
    if let some w := p.W then checkVector s!"points[{k}].W" #[w] 1
    unless 0 < det F do
      throw s!"points[{k}].F: its determinant is {showShort (det F)}, but no material can be \
        turned inside out (J > 0)"
    let pt : GuccionePoint := ⟨F, S, p.W.map RatLit.toRat⟩
    unless decide (PointOk P Ta tol pt) do
      let E := strain F
      for i in [0:3] do
        for j in [0:3] do
          if hi : i < 3 then
            if hj : j < 3 then
              let a : Fin 3 := ⟨i, hi⟩
              let b : Fin 3 := ⟨j, hj⟩
              let lo := stressLo P E a b + active Ta a b
              let hi := stressHi P E a b + active Ta a b
              unless decide (S a b - tol ≤ lo ∧ hi ≤ S a b + tol) do
                throw s!"points[{k}]: S[{i + 1}][{j + 1}] is between {showShort lo} and \
                  {showShort hi} by the law (Q = {showShort (qOf P E)}), \
                  {showShort (S a b)} claimed (tolerance {showShort tol})"
      throw s!"points[{k}]: W is between {showShort (energyLo P E)} and \
        {showShort (energyHi P E)} by the law, {showShort ((pt.W).getD 0)} claimed \
        (tolerance {showShort tol})"
    pts := pts ++ [pt]
  if hC : 0 ≤ P.C then
    if h : (∀ p ∈ pts, PointOk P Ta tol p) ∧ ∀ p ∈ pts, 0 < det p.F then
      pure ⟨P, Ta, tol, pts, hC, h.1, h.2⟩
    else throw "internal: points"
  else throw "internal: material"

/-- `verifyGuccione` of a certificate's JSON value. -/
def verifyGuccioneOfJson (j : Json) : Except String VerifiedGuccione := do
  let cert ← fromJson? (α := GuccioneLit) j
  verifyGuccione cert

/-- Parse a JSON string and `verifyGuccione` it. -/
def verifyGuccioneJson (s : String) : Except String VerifiedGuccione := do
  let j ← Json.parse s
  verifyGuccioneOfJson j

/-! ### Uniaxial fibre stretch of an incompressible block -/

/-- A stretch and the nominal fibre stress claimed for it. -/
structure UniaxialPointLit where
  /-- The fibre stretch `λ > 0`. -/
  stretch : RatLit
  /-- The claimed nominal stress (force per reference area). -/
  nominalStress : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `guccione-uniaxial` certificate. -/
structure GuccioneUniaxialLit where
  /-- Must be `"guccione-uniaxial"`. -/
  kind : String
  /-- The parameters of the law. -/
  material : GuccioneMaterialLit
  /-- Active tension `T_a` along the fibres; none: passive. -/
  activeTension : Option RatLit := none
  /-- Largest accepted difference, in stress units. -/
  tolerance : RatLit
  /-- The stretches and stresses. -/
  points : Array UniaxialPointLit
  /-- The code (for the report). -/
  solver : Option String := none
  deriving FromJson, ToJson, Repr

/-- A point passes: `λ > 0` and the claimed stress within `tol` of the interval that holds the
exact nominal stress. -/
def UniOk (P : Params) (Ta tol : Rat) (pt : Rat × Rat) : Prop :=
  0 < pt.1 ∧ pt.2 - tol ≤ uniLo P Ta pt.1 ∧ uniHi P Ta pt.1 ≤ pt.2 + tol

instance (P : Params) (Ta tol : Rat) (pt : Rat × Rat) : Decidable (UniOk P Ta tol pt) := by
  unfold UniOk; infer_instance

/-- A verified `guccione-uniaxial` certificate. -/
structure VerifiedGuccioneUniaxial where
  /-- Parameters. -/
  P : Params
  /-- Active tension. -/
  Ta : Rat
  /-- Tolerance. -/
  tol : Rat
  /-- The points `(λ, P)`. -/
  points : List (Rat × Rat)
  /-- **Proof** that every point passes. -/
  ok : ∀ pt ∈ points, UniOk P Ta tol pt

/-- Validate a raw `guccione-uniaxial` certificate. -/
def verifyGuccioneUniaxial (cert : GuccioneUniaxialLit) :
    Except String VerifiedGuccioneUniaxial := do
  unless cert.kind = "guccione-uniaxial" do
    throw s!"kind: expected \"guccione-uniaxial\", got \"{cert.kind}\""
  let m := cert.material
  checkVector "material" #[m.C, m.bf, m.bt, m.bfs] 4
  checkVector "tolerance" #[cert.tolerance] 1
  if let some t := cert.activeTension then checkVector "activeTension" #[t] 1
  let P : Params := ⟨m.C.toRat, m.bf.toRat, m.bt.toRat, m.bfs.toRat⟩
  let Ta := (cert.activeTension.map RatLit.toRat).getD 0
  let tol := cert.tolerance.toRat
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  if cert.points.isEmpty then throw "points: none given"
  let mut pts : List (Rat × Rat) := []
  for p in cert.points, k in [0:cert.points.size] do
    checkVector s!"points[{k}]" #[p.stretch, p.nominalStress] 2
    let pt := (p.stretch.toRat, p.nominalStress.toRat)
    unless decide (UniOk P Ta tol pt) do
      unless decide (0 < pt.1) do throw s!"points[{k}].stretch: must be positive"
      throw s!"points[{k}]: at the stretch {showShort pt.1} the nominal stress is between \
        {showShort (uniLo P Ta pt.1)} and {showShort (uniHi P Ta pt.1)} for an incompressible \
        block, {showShort pt.2} claimed (tolerance {showShort tol})"
    pts := pts ++ [pt]
  if h : ∀ pt ∈ pts, UniOk P Ta tol pt then pure ⟨P, Ta, tol, pts, h⟩
  else throw "internal: points"

/-- `verifyGuccioneUniaxial` of a certificate's JSON value. -/
def verifyGuccioneUniaxialOfJson (j : Json) : Except String VerifiedGuccioneUniaxial := do
  let cert ← fromJson? (α := GuccioneUniaxialLit) j
  verifyGuccioneUniaxial cert

/-- Parse a JSON string and `verifyGuccioneUniaxial` it. -/
def verifyGuccioneUniaxialJson (s : String) : Except String VerifiedGuccioneUniaxial := do
  let j ← Json.parse s
  verifyGuccioneUniaxialOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalGuccioneStress

open Englib.Run Englib.Cert Englib.Guccione

/-- Checks `guccione-stress` certificates. -/
def checkGuccione : KindCheck := .json fun j => do
  let V ← verifyGuccioneOfJson j
  let js := V.points.map fun p => det p.F
  let jlo := js.foldl min (js.headD 1)
  let jhi := js.foldl max (js.headD 1)
  pure ("stress-ok",
    s!"  ({V.points.length} points, C = {showShort V.P.C}, b_f = {showShort V.P.bf}, \
      b_t = {showShort V.P.bt}, b_fs = {showShort V.P.bfs}; J = det F from {showShort jlo} to \
      {showShort jhi}; ",
    ["F and S are those of the code at its material points (the checker trusts them)",
      "the stress of the law plus the active tension given: the pressure term of an \
        incompressible material is not checked",
      "F must be given in fibre coordinates (e1 along the fibres)"])

/-- Checks `guccione-uniaxial` certificates. -/
def checkGuccioneUniaxial : KindCheck := .json fun j => do
  let V ← verifyGuccioneUniaxialOfJson j
  let ls := V.points.map (·.1)
  pure ("stress-ok",
    s!"  ({V.points.length} stretches from {showShort (ls.foldl min (ls.headD 1))} to \
      {showShort (ls.foldl max (ls.headD 1))}, C = {showShort V.P.C}, b_f = {showShort V.P.bf}, \
      b_t = {showShort V.P.bt}, active tension {showShort V.Ta}; ",
    ["the stresses are those of the code for the uniaxial test (the checker trusts them)",
      "the exact answer is that of a fully incompressible block (J = 1), lateral faces free: \
        a quasi-incompressible code differs by its volumetric penalty",
      "fibres along the stretch, homogeneous deformation; no other boundary condition"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "guccione-stress", check := checkGuccione },
  { kind := "guccione-uniaxial", check := checkGuccioneUniaxial }]

end Englib.Cert.Kinds.BiomedicalGuccioneStress
