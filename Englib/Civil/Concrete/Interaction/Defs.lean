/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Reinforced concrete sections: axial force and moment from a plane of strain: definitions

The definitions of `Englib.Civil.Concrete.Interaction` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Concrete

namespace Interaction

/-- The parabola-rectangle law of the concrete in compression. -/
structure Law (K : Type) where
  /-- Largest stress. -/
  fc : K
  /-- Strain at which the largest stress is reached. -/
  e : K
  /-- Exponent of the parabola. -/
  n : Nat

/-- A layer of concrete: one width between two depths. -/
structure Layer (K : Type) where
  /-- Depth of its top. -/
  top : K
  /-- Depth of its bottom. -/
  bottom : K
  /-- Width. -/
  width : K

/-- A bar of steel (or a group of bars at one depth). -/
structure Bar (K : Type) where
  /-- Depth. -/
  depth : K
  /-- Area. -/
  area : K

/-- Elastic, then plastic steel: stress `E s` kept between `−f_y` and `f_y`. -/
structure Steel (K : Type) where
  /-- Yield stress. -/
  fy : K
  /-- Modulus. -/
  modulus : K

/-- A section: its concrete law, its steel, its layers of concrete and its bars. -/
structure Section (K : Type) where
  /-- Law of the concrete. -/
  law : Law K
  /-- Steel. -/
  steel : Steel K
  /-- Layers of concrete. -/
  layers : List (Layer K)
  /-- Bars. -/
  bars : List (Bar K)

end Interaction

end Concrete

end Englib

namespace Englib

namespace Concrete

namespace Interaction

namespace Law

variable (L : Law Rat)

/-- The strain kept between `0` and `ε_c`. Over `Rat`, the model's `clampS` (`clampSQ_eq`). -/
def clampSQ (s : Rat) : Rat := min (max s 0) L.e

/-- The stress for the strain `s`: `0` in tension, `f_c (1 − (1 − s/ε_c)ⁿ)` up to `ε_c`, then
`f_c`. Over `Rat`, the model's `stress` (`stressQ_eq`). -/
def stressQ (s : Rat) : Rat := L.fc * (1 - (1 - L.clampSQ s / L.e) ^ L.n)

/-- `∫₀ˢ σ`. Over `Rat`, the model's `G` (`GQ_eq`). -/
def GQ (s : Rat) : Rat :=
  L.fc * (max s 0 - L.e * (1 - (1 - L.clampSQ s / L.e) ^ (L.n + 1)) / (L.n + 1))

/-- `∫₀ˢ t σ(t) dt`. Over `Rat`, the model's `H` (`HQ_eq`). -/
def HQ (s : Rat) : Rat :=
  L.fc * (max s 0 ^ 2 / 2 - L.e ^ 2 * ((1 - (1 - L.clampSQ s / L.e) ^ (L.n + 1)) / (L.n + 1) -
    (1 - (1 - L.clampSQ s / L.e) ^ (L.n + 2)) / (L.n + 2)))

/-- The law in another ordered field (the real numbers).
Over `Rat`, the model's `map` (`mapQ_eq`). -/
def mapQ {Rat' : Type} (f : Rat → Rat') : Law Rat' := ⟨f L.fc, f L.e, L.n⟩

end Law

/-- The stress of the steel for the strain `s`. Over `Rat`, the model's `stress` (`stressQ_eq`). -/
def Steel.stressQ (st : Steel Rat) (s : Rat) : Rat := max (-st.fy) (min st.fy (st.modulus * s))

/-- `∫ σ(ε₀ + k d)` over the depths of one layer (per unit width).
Over `Rat`, the model's `layerN` (`layerNQ_eq`). -/
def layerNQ (L : Law Rat) (e0 k : Rat) (l : Layer Rat) : Rat :=
  if k = 0 then L.stressQ e0 * (l.bottom - l.top)
  else (L.GQ (e0 + k * l.bottom) - L.GQ (e0 + k * l.top)) / k

/-- `∫ σ(ε₀ + k d) d` over the depths of one layer (per unit width).
Over `Rat`, the model's `layerS` (`layerSQ_eq`). -/
def layerSQ (L : Law Rat) (e0 k : Rat) (l : Layer Rat) : Rat :=
  if k = 0 then L.stressQ e0 * (l.bottom ^ 2 - l.top ^ 2) / 2
  else ((L.HQ (e0 + k * l.bottom) - L.HQ (e0 + k * l.top)) -
    e0 * (L.GQ (e0 + k * l.bottom) - L.GQ (e0 + k * l.top))) / k ^ 2

namespace Section

variable (S : Section Rat)

/-- The strains are within the limits: at most `εcu` in the concrete (at the top and bottom of
each layer, hence everywhere in it), between `−εsu` and `εsu` in the bars.
Over `Rat`, the model's `Admissible` (`AdmissibleQ_eq`). -/
def AdmissibleQ (e0 k εcu εsu : Rat) : Prop :=
  (∀ l ∈ S.layers, e0 + k * l.top ≤ εcu ∧ e0 + k * l.bottom ≤ εcu) ∧
    ∀ b ∈ S.bars, -εsu ≤ e0 + k * b.depth ∧ e0 + k * b.depth ≤ εsu

instance (e0 k εcu εsu : Rat) : Decidable (S.AdmissibleQ e0 k εcu εsu) := by
  unfold AdmissibleQ; infer_instance

/-- **Axial force** (compression positive) for the plane of strain `ε(d) = ε₀ + k d`. Over
`Rat`, the model's `axial` (`axialQ_eq`); written by hand. -/
def axialQ (e0 k : Rat) : Rat :=
  (S.layers.map fun l => l.width * layerNQ S.law e0 k l).sum +
    (S.bars.map fun b => b.area * S.steel.stressQ (e0 + k * b.depth)).sum

/-- `∫ σ d` over the section (the moment about the top, depth 0). Over `Rat`, the model's
`firstMoment` (`firstMomentQ_eq`); written by hand. -/
def firstMomentQ (e0 k : Rat) : Rat :=
  (S.layers.map fun l => l.width * layerSQ S.law e0 k l).sum +
    (S.bars.map fun b => b.area * S.steel.stressQ (e0 + k * b.depth) * b.depth).sum

/-- **Moment** about the depth `ref` (positive when the top is compressed more). Over `Rat`, the
model's `moment` (`momentQ_eq`); written by hand. -/
def momentQ (ref e0 k : Rat) : Rat := ref * S.axialQ e0 k - S.firstMomentQ e0 k

end Section

end Interaction

end Concrete

end Englib
