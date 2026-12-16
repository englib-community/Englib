/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Structure.PolygonSection

/-!
# Cross-section certificates (JSON)

A `polygon-section` certificate gives a cross-section bounded by polygons, and its claimed
area, centroid and second moments about the centroid (and, if wanted, elastic section moduli):

```json
{ "kind": "polygon-section", "outer": [[{}, {}], ...], "holes": [[[{}, {}], ...]],
  "area": {}, "centroid": [{}, {}], "Iy": {}, "Iz": {}, "Iyz": {}, "Wy": {}, "Wz": {} }
```

Corners are `(y, z)`. `outer` turns anticlockwise, each hole clockwise. `Iy = ∫ (z − c_z)²`,
`Iz = ∫ (y − c_y)²`, `Iyz = ∫ (y − c_y)(z − c_z)`; `Wy = Iy / max |z − c_z|` and
`Wz = Iz / max |y − c_y|` over the corners (optional).

## Main definitions

* `Cert.PolygonSectionLit`, `Cert.VerifiedPolygonSection`, `Cert.verifyPolygonSectionJson`.

## Main statements

* `Cert.VerifiedPolygonSection.Iy_eq`, `Iz_eq`, `Iyz_eq`: the claimed values are the second
  moments of the section moved so that its centroid is at the origin.

## Implementation notes

The checker computes every value exactly and compares; it also checks that each ring is simple,
that no two rings touch, that the holes are inside the outer ring and outside each other. That
the sums are the integrals over the region is Green's theorem (see `Core.Structure.PolygonSection`).

## Tags

certificate, cross-section, second moment of area, JSON
-/

@[expose] public section

open Finset Englib.Run

namespace Englib.Cert

open PolygonSection

/-- Raw (untrusted) cross-section certificate. -/
structure PolygonSectionLit where
  /-- Must be `"polygon-section"`. -/
  kind : String
  /-- Corners of the outer ring `(y, z)`, anticlockwise. -/
  outer : Array (Array RatLit)
  /-- Corners of each hole, clockwise. -/
  holes : Option (Array (Array (Array RatLit))) := none
  /-- Claimed area. -/
  area : RatLit
  /-- Claimed centroid `(c_y, c_z)`. -/
  centroid : Array RatLit
  /-- Claimed `∫ (z − c_z)²`. -/
  Iy : RatLit
  /-- Claimed `∫ (y − c_y)²`. -/
  Iz : RatLit
  /-- Claimed `∫ (y − c_y)(z − c_z)`. -/
  Iyz : RatLit
  /-- Claimed `Iy / max |z − c_z|` (optional). -/
  Wy : Option RatLit := none
  /-- Claimed `Iz / max |y − c_y|` (optional). -/
  Wz : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- A ring of corners of any length. -/
abbrev Ring := Σ k, Fin k → Pt

/-- The moments of a section: its outer ring plus its holes (which count negatively, being
clockwise). -/
def sectionMoments {n h : ℕ} (outer : Fin n → Pt) (holes : Fin h → Ring) : Moments :=
  ringMoments outer + ∑ a, ringMoments (holes a).2

/-- A verified cross-section certificate. -/
structure VerifiedPolygonSection where
  /-- Corners of the outer ring. -/
  n : ℕ
  /-- Number of holes. -/
  h : ℕ
  /-- The outer ring. -/
  outer : Fin n → Pt
  /-- The holes. -/
  holes : Fin h → Ring
  /-- Area. -/
  area : ℚ
  /-- Centroid. -/
  cy : ℚ
  /-- Centroid. -/
  cz : ℚ
  /-- `∫ (z − c_z)²`. -/
  Iy : ℚ
  /-- `∫ (y − c_y)²`. -/
  Iz : ℚ
  /-- `∫ (y − c_y)(z − c_z)`. -/
  Iyz : ℚ
  /-- **Checked**: every ring is simple. -/
  simple : Simple outer ∧ ∀ a, Simple (holes a).2
  /-- **Checked**: no two rings touch. -/
  apart : (∀ a, Apart outer (holes a).2) ∧ ∀ a b, a ≠ b → Apart (holes a).2 (holes b).2
  /-- **Checked**: every corner of every hole is inside the outer ring and outside the other
  holes. -/
  inside : ∀ a i, Inside ((holes a).2 i) outer ∧ ∀ b, b ≠ a → ¬ Inside ((holes a).2 i) (holes b).2
  /-- **Checked**: the outer ring turns anticlockwise, the holes clockwise. -/
  turns : 0 < (ringMoments outer).A ∧ ∀ a, (ringMoments (holes a).2).A < 0
  /-- **Checked**: the area. -/
  area_eq : area = (sectionMoments outer holes).A
  /-- **Checked**: the area is positive. -/
  area_pos : 0 < area
  /-- **Checked**: the centroid. -/
  cy_eq : cy = (sectionMoments outer holes).Y / area
  /-- **Checked**: the centroid. -/
  cz_eq : cz = (sectionMoments outer holes).Z / area
  /-- **Checked**: the centroidal second moments. -/
  moments_eq : Iy = (sectionMoments outer holes).centroidal.ZZ ∧
    Iz = (sectionMoments outer holes).centroidal.YY ∧
    Iyz = (sectionMoments outer holes).centroidal.YZ

namespace VerifiedPolygonSection

/-- The section moved so that its centroid is at the origin. -/
def centred (V : VerifiedPolygonSection) : Moments :=
  sectionMoments (shift V.outer (-V.cy, -V.cz)) fun a => ⟨_, shift (V.holes a).2 (-V.cy, -V.cz)⟩

/-- The moments of the centred section are the centroidal ones. -/
theorem centred_eq (V : VerifiedPolygonSection) :
    V.centred = (sectionMoments V.outer V.holes).centroidal := by
  have hA : (sectionMoments V.outer V.holes).A ≠ 0 := V.area_eq ▸ V.area_pos.ne'
  rw [← Moments.centroidal_eq _ hA, ← V.area_eq, ← V.cy_eq, ← V.cz_eq]
  unfold centred sectionMoments
  simp only [fanMoments_translate]
  change shiftHom _ _ + ∑ x, shiftHom _ _ = shiftHom _ (_ + _)
  rw [map_add, map_sum]

/-- **`Iy` is `∫ z²` over the section moved so that its centroid is at the origin.** -/
theorem Iy_eq (V : VerifiedPolygonSection) : V.Iy = V.centred.ZZ := by
  rw [V.centred_eq]; exact V.moments_eq.1

/-- **`Iz` is `∫ y²` over the section moved so that its centroid is at the origin.** -/
theorem Iz_eq (V : VerifiedPolygonSection) : V.Iz = V.centred.YY := by
  rw [V.centred_eq]; exact V.moments_eq.2.1

/-- **`Iyz` is `∫ y z` over the section moved so that its centroid is at the origin.** -/
theorem Iyz_eq (V : VerifiedPolygonSection) : V.Iyz = V.centred.YZ := by
  rw [V.centred_eq]; exact V.moments_eq.2.2

end VerifiedPolygonSection

/-- The corners of a ring as points. -/
def ringOf (name : String) (a : Array (Array RatLit)) : Except String Ring := do
  checkMatrix name a a.size 2
  pure ⟨a.size, fun i => (entry a i 0, entry a i 1)⟩

/-- Why a ring is not simple (for messages). -/
def simpleWhy (name : String) (r : Ring) : String := Id.run do
  let v := r.2
  if r.1 < 3 then return s!"{name}: a ring needs at least 3 corners, it has {r.1}"
  let show2 (p : Pt) : String := s!"({showShort p.1}, {showShort p.2})"
  for i in List.finRange r.1 do
    if v i = v (next i) then
      return s!"{name}: corners {i.val} and {(next i).val} are the same point {show2 (v i)}"
  for i in List.finRange r.1 do
    for j in List.finRange r.1 do
      if i.val < j.val ∧ j ≠ next i ∧ i ≠ next j ∧
          decide (SegMeet (v i) (v (next i)) (v j) (v (next j))) then
        return s!"{name}: edges {i.val} (from {show2 (v i)}) and {j.val} (from {show2 (v j)}) \
          cross or touch; a ring must not cross itself"
  for i in List.finRange r.1 do
    let (a, b, c) := (v i, v (next i), v (next (next i)))
    if orient a b c = 0 ∧ (b.1 - a.1) * (c.1 - b.1) + (b.2 - a.2) * (c.2 - b.2) < 0 then
      return s!"{name}: at corner {(next i).val} the edge turns straight back along the \
        previous one"
  return s!"{name}: not a simple ring"

/-- Compare a claimed value with the exact one (for messages). -/
def claimCheck (name : String) (claimed exact : ℚ) : Except String Unit := do
  unless claimed = exact do
    throw s!"{name}: the certificate says {exactText claimed}, but the corners give exactly \
      {exactText exact}"

/-- Validate a raw cross-section certificate. -/
def verifyPolygonSection (c : PolygonSectionLit) : Except String VerifiedPolygonSection := do
  unless c.kind = "polygon-section" do
    throw s!"kind: expected \"polygon-section\", got \"{c.kind}\""
  let ⟨n, outer⟩ ← ringOf "outer" c.outer
  let hs ← (c.holes.getD #[]).toList.zipIdx.mapM fun (a, k) => ringOf s!"holes[{k}]" a
  let h := hs.length
  let holes : Fin h → Ring := fun a => hs.get a
  checkVector "centroid" c.centroid 2
  checkVector "area, Iy, Iz, Iyz" #[c.area, c.Iy, c.Iz, c.Iyz] 4
  if hs1 : Simple outer then
  if hs2 : ∀ a, Simple (holes a).2 then
  if hap1 : ∀ a, Apart outer (holes a).2 then
  if hap2 : ∀ a b, a ≠ b → Apart (holes a).2 (holes b).2 then
  if hin : ∀ a i, Inside ((holes a).2 i) outer ∧
      ∀ b, b ≠ a → ¬ Inside ((holes a).2 i) (holes b).2 then
  if ht : 0 < (ringMoments outer).A ∧ ∀ a, (ringMoments (holes a).2).A < 0 then
    let M := sectionMoments outer holes
    let area := c.area.toRat
    claimCheck "area" area M.A
    if hA : area = M.A then
    if hpos : 0 < area then
      let cy := vecEntry c.centroid 0
      let cz := vecEntry c.centroid 1
      claimCheck "centroid[0] (c_y)" cy (M.Y / area)
      claimCheck "centroid[1] (c_z)" cz (M.Z / area)
      claimCheck "Iy (∫ (z − c_z)²)" c.Iy.toRat M.centroidal.ZZ
      claimCheck "Iz (∫ (y − c_y)²)" c.Iz.toRat M.centroidal.YY
      claimCheck "Iyz (∫ (y − c_y)(z − c_z))" c.Iyz.toRat M.centroidal.YZ
      -- the section moduli: the farthest corners are on the outer ring
      let far (f : Pt → ℚ) : ℚ :=
        (List.finRange n).foldl (fun acc i => max acc |f (outer i)|) 0
      if let some w := c.Wy then
        if w.den = 0 then throw "Wy: zero denominator"
        claimCheck "Wy (Iy / max |z − c_z|)" w.toRat (M.centroidal.ZZ / far (·.2 - cz))
      if let some w := c.Wz then
        if w.den = 0 then throw "Wz: zero denominator"
        claimCheck "Wz (Iz / max |y − c_y|)" w.toRat (M.centroidal.YY / far (·.1 - cy))
      if hc : cy = M.Y / area ∧ cz = M.Z / area ∧ c.Iy.toRat = M.centroidal.ZZ ∧
          c.Iz.toRat = M.centroidal.YY ∧ c.Iyz.toRat = M.centroidal.YZ then
        pure ⟨n, h, outer, holes, area, cy, cz, c.Iy.toRat, c.Iz.toRat, c.Iyz.toRat,
          ⟨hs1, hs2⟩, ⟨hap1, hap2⟩, hin, ht, hA, hpos, hc.1, hc.2.1, hc.2.2⟩
      else throw "internal error: a claimed value does not match"
    else throw "area: the section has no area (the holes take it all)"
    else throw "internal error: the area does not match"
  else
    if ¬ decide (0 < (ringMoments outer).A) then
      throw "outer: its corners turn clockwise; list them anticlockwise"
    let bad := (List.finRange h).find? fun a => ¬ decide ((ringMoments (holes a).2).A < 0)
    throw s!"holes[{(bad.map (·.val)).getD 0}]: its corners turn anticlockwise; list a hole's \
      corners clockwise"
  else
    let why : String := Id.run do
      for a in List.finRange h do
        for i in List.finRange (holes a).1 do
          if ¬ decide (Inside ((holes a).2 i) outer) then
            return s!"holes[{a.val}]: corner {i.val} is not inside the outer ring"
          for b in List.finRange h do
            if b ≠ a ∧ decide (Inside ((holes a).2 i) (holes b).2) then
              return s!"holes[{a.val}]: corner {i.val} lies inside holes[{b.val}]"
      return "holes: a hole is not inside the outer ring"
    throw why
  else
    let pairs := (List.finRange h).flatMap fun a => (List.finRange h).map fun b => (a, b)
    let ab := pairs.find? fun (a, b) => a ≠ b ∧ ¬ decide (Apart (holes a).2 (holes b).2)
    let (a, b) := (ab.map fun (a, b) => (a.val, b.val)).getD (0, 0)
    throw s!"holes[{a}] and holes[{b}] cross or touch"
  else
    let a := (List.finRange h).find? fun a => ¬ decide (Apart outer (holes a).2)
    throw s!"holes[{(a.map (·.val)).getD 0}]: it crosses or touches the outer ring"
  else
    let a := (List.finRange h).find? fun a => ¬ decide (Simple (holes a).2)
    throw (match a with
      | some a => simpleWhy s!"holes[{a.val}]" (holes a)
      | none => "holes: a hole is not a simple ring")
  else throw (simpleWhy "outer" ⟨n, outer⟩)

/-- Parse a JSON string and `verifyPolygonSection` it. -/
def verifyPolygonSectionJson (s : String) : Except String VerifiedPolygonSection := do
  let j ← Json.parse s
  let c ← fromJson? (α := PolygonSectionLit) j
  verifyPolygonSection c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStructurePolygonSection

open Englib.Run Englib.Cert

/-- Checks `polygon-section` certificates. -/
def checkPolygonSection : KindCheck := .simple fun contents => do
  let V ← verifyPolygonSectionJson contents
  pure ("properties-exact",
    s!"  (area {showShort V.area}, centroid ({showShort V.cy}, {showShort V.cz}), \
      Iy {showShort V.Iy}, Iz {showShort V.Iz}, Iyz {showShort V.Iyz}, exact; {V.h} holes; \
      rings simple and apart, holes inside; ",
    ["the corners are those of the real cross-section (from the drawing)",
      "the sums over the edges are the integrals over the region (Green's theorem), and a \
        simple ring bounds one region (Jordan curve theorem): standard mathematics"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "polygon-section", check := checkPolygonSection }]

end Englib.Cert.Kinds.CoreStructurePolygonSection
