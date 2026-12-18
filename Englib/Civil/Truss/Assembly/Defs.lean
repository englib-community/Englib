/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Truss.Equilibrium.Defs
public import Englib.Core.MatQ.Defs

/-!
# Stability of pin-jointed trusses: the checks over `Rat`

The checks of `Englib.Civil.Truss.Assembly` and `Englib.Civil.Truss.Determinacy` that the checker
runs (see there for what they mean), over `Rat` and without their theorems, so that the checker
runs them without Mathlib. Each says which definition of the model it is, and the model proves
it (`Mesh.elongationQ_eq`, `Mesh.AssemblyQ.valid_iff`, `Mesh.RigidBaseQ.valid_iff`, …).

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

variable {n d : Nat}

namespace Mesh

variable (M : Mesh n d Rat)

/-- `⟨xᵥ − xᵤ, uᵥ − uᵤ⟩`, the first-order change of length (times length) of element `e` when
the nodes move by `u`. Over `Rat`, the model's `elongation` (`elongationQ_eq`). -/
def elongationQ (u : Fin n → Fin d → Rat) (e : Edge n) : Rat :=
  (List.ofFn fun k => (M.coords e.v k - M.coords e.u k) * (u e.v k - u e.u k)).sum

/-- An assembly sequence over `Rat`: when each node is placed (`rank`), the `d` constraints that
hold it (`cons`: a member or a direction) and a claimed left inverse of each node's constraint
matrix (`inv`). The model's `Assembly` (`AssemblyQ.toAssembly`). -/
structure AssemblyQ where
  /-- When each node is placed. -/
  rank : Fin n → Nat
  /-- The `d` constraints of each node: a member, or a direction. -/
  cons : Fin n → Fin d → Fin M.numElements ⊕ Fin d
  /-- Claimed left inverse of each node's constraint matrix. -/
  inv : Fin n → Fin d → Fin d → Rat

namespace AssemblyQ

variable {M}

/-- Constraint matrix of node `v`: one row per constraint, the member direction or the unit
vector of the direction. The model's `Assembly.row` (`row_eq`). -/
def row (A : M.AssemblyQ) (v : Fin n) : Fin d → Fin d → Rat := fun i k =>
  match A.cons v i with
  | .inl j => M.coords (M.elem j).v k - M.coords (M.elem j).u k
  | .inr k' => if k = k' then 1 else 0

/-- A constraint may hold node `v`: a member from `v` to an earlier node, or a fixed direction
of `v`. The model's `Assembly.Admissible` (`admissible_iff`). -/
def Admissible (A : M.AssemblyQ) (fixed : Fin n → Fin d → Prop) (v : Fin n) :
    Fin M.numElements ⊕ Fin d → Prop
  | .inl j => ((M.elem j).u = v ∧ A.rank (M.elem j).v < A.rank v) ∨
      ((M.elem j).v = v ∧ A.rank (M.elem j).u < A.rank v)
  | .inr k => fixed v k

variable {fixed : Fin n → Fin d → Prop} [∀ i k, Decidable (fixed i k)]

instance (A : M.AssemblyQ) (v : Fin n) (c : Fin M.numElements ⊕ Fin d) :
    Decidable (A.Admissible fixed v c) := by
  cases c <;> unfold Admissible <;> infer_instance

/-- Node `v` is held: admissible constraints with a checked left inverse. The model's
`Assembly.NodeValid` (`valid_iff`). -/
def NodeValid (A : M.AssemblyQ) (fixed : Fin n → Fin d → Prop) (v : Fin n) : Prop :=
  (∀ i ∈ (MatQ.Enum.elems : List (Fin d)), A.Admissible fixed v (A.cons v i)) ∧
    MatQ.Same (MatQ.mul (A.inv v) (A.row v)) MatQ.one

instance (A : M.AssemblyQ) (v : Fin n) : Decidable (A.NodeValid fixed v) := by
  unfold NodeValid; infer_instance

/-- Every node is held. The model's `Assembly.Valid` (`valid_iff`). -/
def Valid (A : M.AssemblyQ) (fixed : Fin n → Fin d → Prop) : Prop :=
  ∀ v ∈ (MatQ.Enum.elems : List (Fin n)), A.NodeValid fixed v

instance (A : M.AssemblyQ) : Decidable (A.Valid fixed) := by
  unfold Valid; infer_instance

end AssemblyQ

/-- A rigid base over `Rat`: `D` displacement fields (`modes`), `D` base directions (`base`) and a
claimed inverse of the matrix of mode values at the base directions. The model's `RigidBase`
(`RigidBaseQ.toRigidBase`). -/
structure RigidBaseQ (M : Mesh n d Rat) (D : Nat) where
  /-- Displacement fields claimed to stretch no member (e.g. rigid motions). -/
  modes : Fin D → Fin n → Fin d → Rat
  /-- Base directions `(node, direction)`. -/
  base : Fin D → Fin n × Fin d
  /-- Claimed right inverse of `baseMatrix`. -/
  baseInv : Fin D → Fin D → Rat

namespace RigidBaseQ

variable {M} {D : Nat}

/-- Entry `(c, a)`: mode `a` at base direction `c`. -/
def baseMatrix (F : M.RigidBaseQ D) : Fin D → Fin D → Rat :=
  fun c a => F.modes a (F.base c).1 (F.base c).2

/-- The base directions, as a predicate. The model's `RigidBase.Fixed`. -/
def Fixed (F : M.RigidBaseQ D) (i : Fin n) (k : Fin d) : Prop := ∃ c, F.base c = (i, k)

instance (F : M.RigidBaseQ D) (i : Fin n) (k : Fin d) : Decidable (F.Fixed i k) := by
  unfold Fixed; infer_instance

/-- The modes stretch no member and the base matrix has the claimed inverse. The model's
`RigidBase.Valid` (`valid_iff`). -/
def Valid (F : M.RigidBaseQ D) : Prop :=
  (∀ a ∈ (MatQ.Enum.elems : List (Fin D)), ∀ j ∈ (MatQ.Enum.elems : List (Fin M.numElements)),
    M.elongationQ (F.modes a) (M.elem j) = 0) ∧
    MatQ.Same (MatQ.mul F.baseMatrix F.baseInv) MatQ.one

instance (F : M.RigidBaseQ D) : Decidable F.Valid := by
  unfold Valid; infer_instance

end RigidBaseQ

/-- Entry `(p, c)` of the statics matrix `[A | E]` with its reaction columns taken from the
listed directions `rd`: column `inl j` is element `j` (force density 1), column `inr t` the unit
reaction at `rd t`. The model's `Boundary.staticsMatrix.submatrix` (`staticsQ_eq`). -/
def staticsQ (M : Mesh n d Rat) {r : Nat} (rd : Fin r → Fin n × Fin d) (p : Fin n × Fin d) :
    Fin M.numElements ⊕ Fin r → Rat
  | .inl j => M.contribQ (M.elem j) 1 p.1 p.2
  | .inr t => if p = rd t then 1 else 0

end Mesh

namespace Boundary

variable {M : Mesh n d Rat} (B : Boundary M)

/-- The number of restrained directions, counted over the list of all directions. The model's
`numRestraints` (`numRestraintsQ_eq`). -/
def numRestraintsQ : Nat :=
  (MatQ.Enum.elems : List (Fin n × Fin d)).countP fun p => decide (B.Restrained p.1 p.2)

/-- Every listed direction `rd t` is restrained. -/
def ListedRestrained {r : Nat} (rd : Fin r → Fin n × Fin d) : Prop :=
  ∀ t ∈ (MatQ.Enum.elems : List (Fin r)), B.Restrained (rd t).1 (rd t).2

instance {r : Nat} (rd : Fin r → Fin n × Fin d) : Decidable (B.ListedRestrained rd) := by
  unfold ListedRestrained; infer_instance

/-- **Right inverse, sparse**: the stored matrix `S` is the statics matrix with the listed
reaction columns (`staticsQ`), row `p` of `S` vanishes outside the list `supp p` (each column
once), and `S · G = 1` computed over these lists. The model proves that the truss carries every
load (`Cert.RightInvOk.loadCarrying`, in the checker's `Meaning`). -/
def RightInvOk {r : Nat} (rd : Fin r → Fin n × Fin d)
    (S : Fin n × Fin d → Fin M.numElements ⊕ Fin r → Rat)
    (G : Fin M.numElements ⊕ Fin r → Fin n × Fin d → Rat)
    (supp : Fin n × Fin d → List (Fin M.numElements ⊕ Fin r)) : Prop :=
  B.ListedRestrained rd ∧
    (∀ p ∈ (MatQ.Enum.elems : List (Fin n × Fin d)),
      ∀ c ∈ (MatQ.Enum.elems : List (Fin M.numElements ⊕ Fin r)),
        S p c = M.staticsQ rd p c ∧ (c ∉ supp p → S p c = 0)) ∧
    (∀ p ∈ (MatQ.Enum.elems : List (Fin n × Fin d)), (supp p).Nodup) ∧
    ∀ p ∈ (MatQ.Enum.elems : List (Fin n × Fin d)),
      ∀ p' ∈ (MatQ.Enum.elems : List (Fin n × Fin d)),
        ((supp p).map fun c => S p c * G c p').sum = if p = p' then 1 else 0

instance {r : Nat} (rd : Fin r → Fin n × Fin d)
    (S : Fin n × Fin d → Fin M.numElements ⊕ Fin r → Rat)
    (G : Fin M.numElements ⊕ Fin r → Fin n × Fin d → Rat)
    (supp : Fin n × Fin d → List (Fin M.numElements ⊕ Fin r)) :
    Decidable (B.RightInvOk rd S G supp) := by
  unfold RightInvOk; infer_instance

/-- **The supports stop every combination of the modes**: the listed directions `rd` are
restrained and `L` is a left inverse of the matrix of the modes at them. -/
def SupportOk {D r : Nat} (F : M.RigidBaseQ D) (rd : Fin r → Fin n × Fin d)
    (L : Fin D → Fin r → Rat) : Prop :=
  B.ListedRestrained rd ∧
    MatQ.Same (MatQ.mul L fun t a => F.modes a (rd t).1 (rd t).2) MatQ.one

instance {D r : Nat} (F : M.RigidBaseQ D) (rd : Fin r → Fin n × Fin d)
    (L : Fin D → Fin r → Rat) : Decidable (B.SupportOk F rd L) := by
  unfold SupportOk; infer_instance

/-- `u` is a mechanism: it vanishes on the restrained directions and stretches no member. The
model's `IsMechanism` (`isMechanismQ_iff`). -/
def IsMechanismQ (u : Fin n → Fin d → Rat) : Prop :=
  (∀ i ∈ (MatQ.Enum.elems : List (Fin n)), ∀ k ∈ (MatQ.Enum.elems : List (Fin d)),
    (¬ B.Restrained i k ∨ u i k = 0)) ∧
    ∀ j ∈ (MatQ.Enum.elems : List (Fin M.numElements)), M.elongationQ u (M.elem j) = 0

instance (u : Fin n → Fin d → Rat) : Decidable (B.IsMechanismQ u) := by
  unfold IsMechanismQ
  have : ∀ i k, Decidable (¬ B.Restrained i k ∨ u i k = 0) := fun _ _ => inferInstance
  infer_instance

/-- **The truss carries every load**, by one of three checked proofs: a sparse right inverse of
the statics matrix, an assembly from the ground, or an assembly relative to a rigid base that
the supports stop. The model's `LoadCarrying` follows (`Cert.StableQ.loadCarrying`, in the
checker's `Meaning`). -/
inductive StableQ : Prop
  /-- A sparse right inverse of the statics matrix (`RightInvOk`). -/
  | rightInv {r : Nat} (rd : Fin r → Fin n × Fin d)
      (S : Fin n × Fin d → Fin M.numElements ⊕ Fin r → Rat)
      (G : Fin M.numElements ⊕ Fin r → Fin n × Fin d → Rat)
      (supp : Fin n × Fin d → List (Fin M.numElements ⊕ Fin r))
      (h : B.RightInvOk rd S G supp)
  /-- An assembly from the ground: direction constraints are supports. -/
  | ground (A : M.AssemblyQ) (h : A.Valid B.Restrained)
  /-- An assembly relative to a rigid base, which the supports stop. -/
  | rigid {D r : Nat} (F : M.RigidBaseQ D) (A : M.AssemblyQ) (rd : Fin r → Fin n × Fin d)
      (L : Fin D → Fin r → Rat) (hF : F.Valid) (hA : A.Valid F.Fixed) (hL : B.SupportOk F rd L)

end Boundary

end Englib
