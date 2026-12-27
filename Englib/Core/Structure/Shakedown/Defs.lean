/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Shakedown of discrete ductile structures: definitions

The checks of `Englib.Core.Structure.Shakedown.Discrete` that the checker runs (see there for what
they mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Shakedown

/-- A part of the structure with its own internal forces: a bar (its axial force), a beam (the
moments at its two ends), a point of a body (its stresses). -/
structure Part where
  /-- Number of internal forces. -/
  size : Nat
  /-- What a unit of each internal force adds to the equations of equilibrium:
  `(equation, coefficient)`. -/
  columns : Fin size → List (Nat × Rat)
  /-- Flexibility: elastic strains per internal force. -/
  flex : Fin size → Fin size → Rat
  /-- The strength: `∑ nᵢ sᵢ ≤ c` for every pair `(n, c)`. -/
  limits : List ((Fin size → Rat) × Rat)

variable {E : Nat}

/-- One number per internal force of every part. -/
abbrev Field (el : Fin E → Part) := (e : Fin E) → Fin (el e).size → Rat

/-- Sum over the internal forces of a part. -/
def psum {n : Nat} (f : Fin n → Rat) : Rat := MatQ.sum f

/-- Add up values by position: entry `i` is the sum of the second numbers of the pairs with first
number `i`. -/
def gather (d : Nat) (l : List (Nat × Rat)) : Array Rat :=
  l.foldl (fun t p => t.modify p.1 (· + p.2)) (Array.replicate d 0)

/-- What the internal forces `s` add to the equations, term by term. -/
def terms (el : Fin E → Part) (s : Field el) : List (Nat × Rat) :=
  (List.finRange E).flatMap fun e => (List.finRange (el e).size).flatMap fun i =>
    ((el e).columns i).map fun p => (p.1, p.2 * s e i)

/-- Equilibrium with the nodal loads `p` (one per equation): `A s = p`. -/
def BalancedQ (el : Fin E → Part) (s : Field el) (p : Array Rat) : Prop :=
  gather p.size (terms el s) = p

/-- The strain of internal force `i` of part `e` from the displacement `u`: `(uᵀ A)`. -/
def strainOf (el : Fin E → Part) (u : Array Rat) : Field el := fun e i =>
  (((el e).columns i).map fun p => p.2 * u.getD p.1 0).sum

/-- Compatibility: the elastic strains `F s` and the imposed strains `θ` fit the displacement
`u`. -/
def FitsQ (el : Fin E → Part) (s θ : Field el) (u : Array Rat) : Prop :=
  ∀ e i, psum (fun j => (el e).flex i j * s e j) + θ e i = strainOf el u e i

/-- The internal forces `s` are within the strength of every part. -/
def WithinQ (el : Fin E → Part) (s : Field el) : Prop :=
  ∀ e, ∀ r ∈ (el e).limits, psum (fun i => r.1 i * s e i) ≤ r.2

/-- A corner of the range of loads, with its elastic answer. -/
structure Corner (el : Fin E → Part) where
  /-- Nodal loads, one per equation. -/
  load : Array Rat
  /-- Imposed strains. -/
  imposed : Field el
  /-- The elastic internal forces. -/
  s : Field el
  /-- The elastic displacement. -/
  u : Array Rat

/-- The elastic answer is right. -/
def Corner.OK {el : Fin E → Part} (d : Nat) (c : Corner el) : Prop :=
  c.load.size = d ∧ BalancedQ el c.s c.load ∧ FitsQ el c.s c.imposed c.u

/-- A part is usable: at least one limit, every limit above 0, its equations exist, and its
flexibility is symmetric and positive definite, shown by `κ > 0` and an `L D Lᵀ` factorisation of
`flex − κ`. -/
def Part.OK (d : Nat) (p : Part) (κ : Rat) (L : Fin p.size → Fin p.size → Rat)
    (D : Fin p.size → Rat) : Prop :=
  0 < p.size ∧ p.limits ≠ [] ∧ (∀ r ∈ p.limits, 0 < r.2) ∧ (∀ i, ∀ t ∈ p.columns i, t.1 < d) ∧
    0 < κ ∧ MatQ.PSDCert (MatQ.sub p.flex (MatQ.smul κ MatQ.one)) L D

/-- Melan's condition at the load factor `f`: `ρ` is self-balanced, and `f s + ρ` is within the
strength at every corner. -/
def SafeQ (el : Fin E → Part) (d : Nat) (cs : List (Corner el)) (f : Rat) (ρ : Field el) : Prop :=
  BalancedQ el ρ (Array.replicate d 0) ∧ ∀ c ∈ cs, WithinQ el fun e i => f * c.s e i + ρ e i

/-- The elastic energy of `ρ`: `½ ρ · F ρ`. -/
def energyQ (el : Fin E → Part) (ρ : Field el) : Rat :=
  ((List.finRange E).map fun e =>
    psum fun i => ρ e i * psum fun j => (el e).flex i j * ρ e j).sum / 2

/-- The bound of the total plastic work at the load factor `g < f`, from forces `ρ` that are safe at
`f`: `f / (f − g) · (g / f)² · ½ ρ · F ρ`. -/
def workBoundQ (el : Fin E → Part) (f g : Rat) (ρ : Field el) : Rat :=
  f / (f - g) * ((g / f) * (g / f) * energyQ el ρ)

/-- Plastic multipliers of the limits of every part, one list per part. -/
abbrev Multipliers (E : Nat) := Fin E → List Rat

/-- The plastic strain of the multipliers: `∑ λ n`. -/
def plasticOf (el : Fin E → Part) (lam : Multipliers E) : Field el := fun e i =>
  (((el e).limits.zip (lam e)).map fun p => p.2 * p.1.1 i).sum

/-- The plastic work of the multipliers: `∑ λ c`. -/
def plasticWork (el : Fin E → Part) (lam : Multipliers E) : Rat :=
  ((List.finRange E).map fun e => (((el e).limits.zip (lam e)).map fun p => p.2 * p.1.2).sum).sum

/-- Work of the internal forces `s` on the strains `x`. -/
def workOn (el : Fin E → Part) (s x : Field el) : Rat :=
  ((List.finRange E).map fun e => psum fun i => s e i * x e i).sum

/-- Work of the elastic forces at the corners on the plastic strains there. -/
def elasticWork (el : Fin E → Part) (cs : List (Corner el × Multipliers E)) : Rat :=
  (cs.map fun c => workOn el c.1.s (plasticOf el c.2)).sum

/-- A mechanism of a load cycle: multipliers that are not negative at each corner, whose plastic
strains add up to one that fits the displacement `v`, and on which the elastic forces do positive
work. -/
def MechanismQ (el : Fin E → Part) (cs : List (Corner el × Multipliers E)) (v : Array Rat) : Prop :=
  (∀ c ∈ cs, ∀ e, ∀ x ∈ c.2 e, 0 ≤ x) ∧
  (∀ e i, (cs.map fun c => plasticOf el c.2 e i).sum = strainOf el v e i) ∧
  0 < elasticWork el cs

/-- Koiter's bound of the load factor from a mechanism: plastic work over elastic work. -/
def upperQ (el : Fin E → Part) (cs : List (Corner el × Multipliers E)) : Rat :=
  (cs.map fun c => plasticWork el c.2).sum / elasticWork el cs

section Decidable

variable (el : Fin E → Part)

instance (s : Field el) (p : Array Rat) : Decidable (BalancedQ el s p) := by
  unfold BalancedQ; infer_instance

instance (s θ : Field el) (u : Array Rat) : Decidable (FitsQ el s θ u) := by
  unfold FitsQ; infer_instance

instance (s : Field el) : Decidable (WithinQ el s) := by unfold WithinQ; infer_instance

instance (d : Nat) (c : Corner el) : Decidable (c.OK d) := by unfold Corner.OK; infer_instance

instance (d : Nat) (p : Part) (κ : Rat) (L : Fin p.size → Fin p.size → Rat) (D : Fin p.size → Rat) :
    Decidable (p.OK d κ L D) := by
  have : Decidable (p.limits ≠ []) := decidable_of_iff (p.limits.isEmpty = false) (by simp)
  unfold Part.OK; infer_instance

instance (d : Nat) (cs : List (Corner el)) (f : Rat) (ρ : Field el) :
    Decidable (SafeQ el d cs f ρ) := by unfold SafeQ; infer_instance

instance (cs : List (Corner el × Multipliers E)) (v : Array Rat) :
    Decidable (MechanismQ el cs v) := by unfold MechanismQ; infer_instance

end Decidable

end Shakedown

end Englib
