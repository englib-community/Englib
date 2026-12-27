/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Interval.Defs

/-!
# Laminates of thin plies: definitions

The definitions of `Englib.Materials.Laminate` that the checker runs (see there for what they mean),
without Mathlib. The linear maps are stated for any numbers: the checker runs them on fractions,
the theorems speak of the real numbers.

## Field

ANZSRC 2020 `401602`
-/

@[expose] public section
universe u v

namespace Englib

namespace Laminate

/-- Three components: in the plane axes `x, y` and the shear, or along the fibres, across them
and the shear. -/
structure V3 (α : Type u) where
  /-- First normal component. -/
  x : α
  /-- Second normal component. -/
  y : α
  /-- Shear component. -/
  s : α

namespace V3

/-- The same function applied to each component. -/
def map {α : Type u} {β : Type v} (f : α → β) (a : V3 α) : V3 β := ⟨f a.x, f a.y, f a.s⟩

/-- `a + c b`. -/
def addMul {α : Type u} [Add α] [Mul α] (a : V3 α) (c : α) (b : V3 α) : V3 α :=
  ⟨a.x + c * b.x, a.y + c * b.y, a.s + c * b.s⟩

/-- No component. -/
def zero {α : Type u} [OfNat α 0] : V3 α := ⟨0, 0, 0⟩

end V3

/-- A ply in the numbers of its equations: the direction of its fibres (cosine `c` and sine `s` of
the angle with the axis `x`), its stiffnesses along its own axes, and its two faces, measured from
the middle of the laminate. -/
structure Layer (α : Type u) where
  /-- Cosine of the angle of the fibres. -/
  c : α
  /-- Sine of the angle of the fibres. -/
  s : α
  /-- Stiffness along the fibres. -/
  q11 : α
  /-- Coupling stiffness. -/
  q12 : α
  /-- Stiffness across the fibres. -/
  q22 : α
  /-- Shear stiffness. -/
  q66 : α
  /-- Lower face. -/
  z1 : α
  /-- Upper face. -/
  z2 : α

namespace Layer

variable {α : Type u} [Add α] [Sub α] [Mul α]

/-- The same ply with the function `f` applied to its numbers. -/
def map {α : Type u} {β : Type v} (f : α → β) (L : Layer α) : Layer β :=
  ⟨f L.c, f L.s, f L.q11, f L.q12, f L.q22, f L.q66, f L.z1, f L.z2⟩

/-- The strain along the fibres, across them, and the shear strain between, from the strain
`(εx, εy, γxy)` of the laminate. -/
def strain (L : Layer α) (e : V3 α) : V3 α :=
  ⟨L.c * L.c * e.x + L.s * L.s * e.y + L.c * L.s * e.s,
    L.s * L.s * e.x + L.c * L.c * e.y - L.c * L.s * e.s,
    (L.c * L.s + L.c * L.s) * (e.y - e.x) + (L.c * L.c - L.s * L.s) * e.s⟩

/-- **The stress along the fibres, across them, and the shear stress**, from the strain of the
laminate: Hooke's law of a thin ply. -/
def stress (L : Layer α) (e : V3 α) : V3 α :=
  let d := L.strain e
  ⟨L.q11 * d.x + L.q12 * d.y, L.q12 * d.x + L.q22 * d.y, L.q66 * d.s⟩

/-- The stress `(σx, σy, τxy)` in the axes of the laminate, from the one along the fibres. -/
def turn (L : Layer α) (t : V3 α) : V3 α :=
  ⟨L.c * L.c * t.x + L.s * L.s * t.y - (L.c * L.s + L.c * L.s) * t.s,
    L.s * L.s * t.x + L.c * L.c * t.y + (L.c * L.s + L.c * L.s) * t.s,
    L.c * L.s * (t.x - t.y) + (L.c * L.c - L.s * L.s) * t.s⟩

end Layer

/-- The deformation of a laminate, or the loads on it: the strain of its middle plane and its
curvatures, or the forces and the moments for a unit of width. -/
abbrev Pair (α : Type u) := V3 α × V3 α

namespace Pair

/-- `a + c b`. -/
def addMul {α : Type u} [Add α] [Mul α] (a : Pair α) (c : α) (b : Pair α) : Pair α :=
  (a.1.addMul c b.1, a.2.addMul c b.2)

/-- No component. -/
def zero {α : Type u} [OfNat α 0] : Pair α := (V3.zero, V3.zero)

/-- The component `i`, from 0 to 5: three of the first part, then three of the second. -/
def get {α : Type u} (a : Pair α) : Nat → α
  | 0 => a.1.x
  | 1 => a.1.y
  | 2 => a.1.s
  | 3 => a.2.x
  | 4 => a.2.y
  | _ => a.2.s

/-- The pair with the components `f 0, …, f 5`. -/
def of {α : Type u} (f : Nat → α) : Pair α := (⟨f 0, f 1, f 2⟩, ⟨f 3, f 4, f 5⟩)

/-- The sum of the columns `C 0, …, C 5`, each times the component of `a`. -/
def comb {α : Type u} [Add α] [Mul α] [OfNat α 0] (C : Nat → Pair α) (a : Pair α) : Pair α :=
  (((((zero.addMul (a.get 0) (C 0)).addMul (a.get 1) (C 1)).addMul (a.get 2) (C 2)).addMul
    (a.get 3) (C 3)).addMul (a.get 4) (C 4)).addMul (a.get 5) (C 5)

end Pair

/-- The strain at the height `z`: plane sections stay plane. -/
def at_ {α : Type u} [Add α] [Mul α] (d : Pair α) (z : α) : V3 α := d.1.addMul z d.2

/-- The forces and moments of one ply: `∫ σ dz` and `∫ σ z dz` over its thickness, for the
deformation `d` (`A d₁ + B d₂` and `B d₁ + D d₂`). -/
def plyLoads (L : Layer Rat) (d : Pair Rat) : Pair Rat :=
  let t := L.turn (L.stress d.1)
  let k := L.turn (L.stress d.2)
  let w0 := L.z2 - L.z1
  let w1 := (L.z2 ^ 2 - L.z1 ^ 2) / 2
  let w2 := (L.z2 ^ 3 - L.z1 ^ 3) / 3
  ((V3.zero.addMul w0 t).addMul w1 k, (V3.zero.addMul w1 t).addMul w2 k)

/-- The forces and moments of all plies. -/
def loads (l : List (Layer Rat)) (d : Pair Rat) : Pair Rat :=
  l.foldr (fun L a => a.addMul 1 (plyLoads L d)) Pair.zero

/-- The pair with 1 at the component `i` and 0 elsewhere. -/
def unit (i : Nat) : Pair Rat := Pair.of fun j => if j = i then 1 else 0

/-- Whether two pairs are the same. -/
def same (a b : Pair Rat) : Bool :=
  a.1.x == b.1.x && a.1.y == b.1.y && a.1.s == b.1.s && a.2.x == b.2.x && a.2.y == b.2.y &&
    a.2.s == b.2.s

/-- Whether the columns `C` (the deformations for unit loads) invert the stiffness of the laminate,
from both sides. -/
def inverts (l : List (Layer Rat)) (C : Nat → Pair Rat) : Bool :=
  (List.range 6).all fun i => same (Pair.comb C (loads l (unit i))) (unit i) &&
    same (loads l (C i)) (unit i)

/-- The strengths of a ply: along the fibres in tension and compression, across them in tension
and compression, and in shear, all above 0; and the interaction `F₁₂` of the Tsai–Wu criterion. -/
structure Strength (α : Type u) where
  /-- Tension along the fibres. -/
  xt : α
  /-- Compression along the fibres. -/
  xc : α
  /-- Tension across the fibres. -/
  yt : α
  /-- Compression across the fibres. -/
  yc : α
  /-- Shear. -/
  s : α
  /-- Interaction of the two normal stresses (Tsai–Wu only). -/
  f12 : α

/-- A criterion for the first failure of a ply:

* `maxStress`: each stress over its strength is at most 1;
* `tsaiWu`: `F₁ σ₁ + F₂ σ₂ + F₁₁ σ₁² + F₂₂ σ₂² + F₆₆ τ² + 2 F₁₂ σ₁ σ₂ ≤ 1`, with `F₁ = 1/Xt − 1/Xc`,
  `F₁₁ = 1/(Xt Xc)`, the same across the fibres, and `F₆₆ = 1/S²`. -/
inductive Crit where
  /-- The greatest stress. -/
  | maxStress
  /-- Tsai–Wu. -/
  | tsaiWu

/-- The value of the criterion for a stress along the axes of the ply: it holds when the value is
at most 1. -/
def Crit.value (c : Crit) (S : Strength Rat) (t : V3 Rat) : Rat :=
  match c with
  | .maxStress =>
    max (max (max (t.x / S.xt) (-t.x / S.xc)) (max (t.y / S.yt) (-t.y / S.yc)))
      (max (t.s / S.s) (-t.s / S.s))
  | .tsaiWu =>
    (1 / S.xt - 1 / S.xc) * t.x + (1 / S.yt - 1 / S.yc) * t.y + t.x * t.x / (S.xt * S.xc) +
      t.y * t.y / (S.yt * S.yc) + t.s * t.s / (S.s * S.s) + 2 * S.f12 * (t.x * t.y)

/-- Whether the strengths are above 0 and, for Tsai–Wu, the interaction small enough that the
admissible stresses are bounded: `F₁₂² Xt Xc Yt Yc < 1`. -/
def Crit.Valid (c : Crit) (S : Strength Rat) : Prop :=
  (0 < S.xt ∧ 0 < S.xc ∧ 0 < S.yt ∧ 0 < S.yc ∧ 0 < S.s) ∧
    match c with
    | .maxStress => True
    | .tsaiWu => S.f12 ^ 2 * (S.xt * S.xc) * (S.yt * S.yc) < 1

instance (c : Crit) (S : Strength Rat) : Decidable (c.Valid S) := by
  cases c <;> unfold Crit.Valid <;> infer_instance

/-- The greatest value of `f` over the ends of the ranges: `s` plus each direction times either end
of its range; with the ends that give it (`true`: the greatest). -/
def peakOver (f : V3 Rat → Rat) : V3 Rat → List (V3 Rat × Interval Rat) → Rat × List Bool
  | s, [] => (f s, [])
  | s, (d, I) :: t =>
    let a := peakOver f (s.addMul I.lo d) t
    if I.lo = I.hi then (a.1, false :: a.2)
    else
      let b := peakOver f (s.addMul I.hi d) t
      if a.1 < b.1 then (b.1, true :: b.2) else (a.1, false :: a.2)

/-- The data of a laminate: its plies with their strengths, the criterion, the ranges of the six
loads (forces `Nx, Ny, Nxy`, moments `Mx, My, Mxy`, for a unit of width), and the deformations for
unit loads, found by the checker. -/
structure Data where
  /-- The plies, from the lower face up. -/
  plies : List (Layer Rat × Strength Rat)
  /-- The criterion. -/
  crit : Crit
  /-- The ranges of the loads. -/
  load : Pair (Interval Rat)
  /-- The deformations for unit loads. -/
  columns : Array (Pair Rat)

namespace Data

/-- The plies without their strengths. -/
def layers (d : Data) : List (Layer Rat) := d.plies.map (·.1)

/-- The deformation for a unit of the load `i`. -/
def column (d : Data) (i : Nat) : Pair Rat := d.columns.getD i Pair.zero

/-- The stress of a ply at the height `z` for a unit of each load, with the range of the load. -/
def dirs (d : Data) (L : Layer Rat) (z : Rat) : List (V3 Rat × Interval Rat) :=
  (List.range 6).map fun i => (L.stress (at_ (d.column i) z), d.load.get i)

/-- The greatest value of the criterion in a ply, at one of its faces, over all loads. -/
def facePeak (d : Data) (p : Layer Rat × Strength Rat) (z : Rat) : Rat × List Bool :=
  peakOver (d.crit.value p.2) V3.zero (d.dirs p.1 z)

/-- Whether the numbers of a ply have a meaning: a direction of length 1, stiffnesses of a stable
material, a thickness above 0, strengths above 0. -/
def PlyOk (d : Data) (p : Layer Rat × Strength Rat) : Prop :=
  p.1.c ^ 2 + p.1.s ^ 2 = 1 ∧ 0 < p.1.q11 ∧ 0 < p.1.q22 ∧ 0 < p.1.q66 ∧
    p.1.q12 ^ 2 < p.1.q11 * p.1.q22 ∧ p.1.z1 < p.1.z2 ∧ d.crit.Valid p.2

instance (d : Data) (p : Layer Rat × Strength Rat) : Decidable (d.PlyOk p) := by
  unfold PlyOk; infer_instance

/-- Whether the faces of the plies follow each other, from `z` on. -/
def stacked : List (Layer Rat) → Rat → Bool
  | [], _ => true
  | L :: t, z => decide (L.z1 = z) && stacked t L.z2

/-- **The test**: plies that have a meaning and lie on each other, ranges that are not empty,
deformations that invert the stiffness, and at both faces of every ply a value of at most 1 for
every end of the ranges. -/
def Check (d : Data) : Prop :=
  d.plies ≠ [] ∧ (∀ p ∈ d.plies, d.PlyOk p) ∧
    stacked d.layers ((d.layers.head?.map (·.z1)).getD 0) = true ∧
    (∀ i ∈ List.range 6, (d.load.get i).lo ≤ (d.load.get i).hi) ∧
    inverts d.layers d.column = true ∧
    ∀ p ∈ d.plies, (d.facePeak p p.1.z1).1 ≤ 1 ∧ (d.facePeak p p.1.z2).1 ≤ 1

instance (d : Data) : Decidable d.Check := by unfold Check; infer_instance

end Data

end Laminate

end Englib
