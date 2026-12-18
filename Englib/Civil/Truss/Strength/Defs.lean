/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Truss.Boundary.Defs
public import Englib.Civil.Truss.Equilibrium.Defs

/-!
# Member strength and buckling checks under named, versioned laws: definitions

The definitions of `Englib.Civil.Truss.Strength` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

/-- Section and material properties of a truss member. -/
structure MemberProps (K : Type) where
  /-- Cross-section area `A`. -/
  area : K
  /-- Allowable axial stress `σ_allow` (material safety factor included). -/
  allowStress : K
  /-- Yield stress `σ_y` (no safety factor); used by `BucklingLaw.johnsonV1`. -/
  yieldStress : K
  /-- Young's modulus `E`. -/
  young : K
  /-- Second moment of area `I` about the buckling (weak) axis. -/
  inertia : K

/-- A named, versioned buckling law. The version is part of the law. -/
inductive BucklingLaw where
  /-- Euler's elastic load, version 1: `π² E I / (γ (k ℓ)²)`. -/
  | eulerV1
  /-- Johnson's parabola, version 1: `A σ_y (1 − A σ_y (k ℓ)² / (4 π² E I)) / γ`,
  only where `A σ_y (k ℓ)² ≤ 2 π² E I`. -/
  | johnsonV1
  deriving DecidableEq, Repr

/-- The name of a law, as written in certificates. -/
def BucklingLaw.name : BucklingLaw → String
  | eulerV1 => "euler"
  | johnsonV1 => "johnson-parabola"

/-- The version of a law, as written in certificates. -/
def BucklingLaw.version : BucklingLaw → Nat
  | eulerV1 => 1
  | johnsonV1 => 1

/-- Every available law. -/
def BucklingLaw.all : List BucklingLaw := [eulerV1, johnsonV1]

/-- Find a law by exact name and version. -/
def BucklingLaw.find? (name : String) (version : Nat) : Option BucklingLaw :=
  all.find? fun l => l.name == name && l.version == version

/-- Parameters of a buckling check. -/
structure BucklingParams (K : Type) where
  /-- Safety factor `γ` on the law's load. -/
  factor : K
  /-- Effective length factor `k` (`1` for pinned ends): effective length `k ℓ`. -/
  lengthFactor : K
  /-- Rational used in place of `π²`; safe when at most `π²`. -/
  piSq : K

/-- The largest value of `piSq` the certificate checker accepts: the square of
the first 20 decimals of `π` (Mathlib's `Real.pi_gt_d20`). -/
def piSqCertified : Rat := (314159265358979323846 / 100000000000000000000) ^ 2

namespace Mesh

variable {n d : Nat} (M : Mesh n d Rat)

/-- **Strength check** of a member with force density `q`: `q² ℓ² ≤ (A σ_allow)²`. Over `Rat`,
the model's `StrengthOK` (`StrengthOKQ_eq`); written by hand. -/
def StrengthOKQ (p : MemberProps Rat) (e : Edge n) (q : Rat) : Prop :=
  0 ≤ p.area * p.allowStress ∧ q ^ 2 * M.sqLengthQ e ≤ (p.area * p.allowStress) ^ 2

/-- **Buckling check** under `law`, for a member in compression (`q < 0`), written without
square roots; tension members pass. Over `Rat`, the model's `BucklingOK` (`BucklingOKQ_eq`);
written by hand. -/
def BucklingOKQ (law : BucklingLaw) (p : MemberProps Rat) (b : BucklingParams Rat)
    (e : Edge n) (q : Rat) : Prop :=
  q < 0 → 0 < b.factor ∧ 0 < b.lengthFactor ∧ 0 < b.piSq ∧ 0 < p.young * p.inertia ∧
    match law with
    | .eulerV1 =>
      b.factor ^ 2 * (q ^ 2 * M.sqLengthQ e) * (b.lengthFactor ^ 2 * M.sqLengthQ e) ^ 2 ≤
        (b.piSq * (p.young * p.inertia)) ^ 2
    | .johnsonV1 =>
      0 < p.area * p.yieldStress ∧
      p.area * p.yieldStress * (b.lengthFactor ^ 2 * M.sqLengthQ e) ≤
        2 * b.piSq * (p.young * p.inertia) ∧
      b.factor ^ 2 * (q ^ 2 * M.sqLengthQ e) ≤
        (p.area * p.yieldStress * (1 - p.area * p.yieldStress *
          (b.lengthFactor ^ 2 * M.sqLengthQ e) / (4 * b.piSq * (p.young * p.inertia)))) ^ 2

instance (p : MemberProps Rat) (e : Edge n) (q : Rat) : Decidable (M.StrengthOKQ p e q) := by
  unfold StrengthOKQ; infer_instance

instance (law : BucklingLaw) (p : MemberProps Rat) (b : BucklingParams Rat) (e : Edge n)
    (q : Rat) : Decidable (M.BucklingOKQ law p b e q) := by
  cases law <;> unfold BucklingOKQ <;> infer_instance

end Mesh

namespace TrussSolution

variable {n d : Nat} {M : Mesh n d Rat} {B : Boundary M}

/-- **Design check** of a truss state: every member passes the strength check and, if
compressed, the buckling check of `law` with parameters `b`. Over `Rat`, the model's `DesignOK`
(`DesignOKQ_eq`); written by hand. -/
def DesignOKQ (S : TrussSolution B) (law : BucklingLaw)
    (props : Fin M.numElements → MemberProps Rat)
    (b : BucklingParams Rat) : Prop :=
  ∀ j, M.StrengthOKQ (props j) (M.elem j) (S.q j) ∧
    M.BucklingOKQ law (props j) b (M.elem j) (S.q j)

instance (S : TrussSolution B) (law : BucklingLaw) (props : Fin M.numElements → MemberProps Rat)
    (b : BucklingParams Rat) : Decidable (S.DesignOKQ law props b) := by
  unfold DesignOKQ; infer_instance

end TrussSolution

end Englib
