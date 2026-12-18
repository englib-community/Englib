/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Truss.Determinacy
public import Englib.Civil.Truss.Assembly.Defs
public import Englib.Core.MatQ

/-!
# Assembly sequences (Henneberg-type constructions)

A classical sufficient condition for stability: place the nodes one after
another so that each new node is held by `d` **independent** constraints,
each one a member to a node placed **earlier** or a fixed direction of the
node (Henneberg's type-I construction). Read backwards, the sequence is the
**method of joints**: at the last node, `d` unknown forces solve a `d × d`
system, and so on.

Two ways to use it:

* **From the ground** (fixed directions = the supports): every node is held
  by supports and earlier nodes, so the truss has no mechanism.
* **With a rigid base**: many trusses, such as a simply supported Warren
  truss, cannot be assembled from the ground, because the supports hold the
  truss only as a whole (engineers first find the reactions from global
  equilibrium). Kinematically: take `D` displacement fields that stretch no
  member (typically the `d(d+1)/2` rigid motions) and `D` base directions on
  which they are independent; assemble the free truss relative to the base.
  Then every displacement that stretches no member is a combination of the
  modes, and if the supports stop every combination, no mechanism exists.

## Main definitions

* `Mesh.Assembly`: ranks, the `d` constraints of each node (a member
  `Sum.inl j` or a direction `Sum.inr k`), and claimed `d × d` left inverses.
* `Mesh.Assembly.Valid fixed` (decidable): every node is held.
* `Mesh.RigidBase D`: modes, base directions and a claimed inverse;
  `Mesh.RigidBase.Valid` (decidable); `Boundary.supportMatrix`.

## Main statements

* `Mesh.Assembly.Valid.eq_zero`: a displacement that stretches no member and
  vanishes on the fixed directions is zero (any commutative ring).
* `Mesh.RigidBase.Valid.eq_combination`: relative to a valid rigid base,
  every displacement that stretches no member is a combination of the modes.
* `Boundary.eq_zero_of_assembly`, `Boundary.eq_zero_of_rigidBase`: no
  nonzero mechanism; hence `Boundary.loadCarrying_of_assembly`,
  `Boundary.loadCarrying_of_rigidBase` over a field, and
  `Boundary.loadCarrying_of_rigidBase_rows` with some of the support rows.
* `Mesh.AssemblyQ.valid_iff`, `Mesh.RigidBaseQ.valid_iff`, `Boundary.isMechanismQ_iff`,
  `Boundary.staticsQ_eq`, `Boundary.numRestraintsQ_eq`, `Mesh.elongationQ_eq`: the checker's
  definitions over `ℚ` (`Englib.Civil.Truss.Assembly.Defs`) are the model's.

## Implementation notes

Certificates built on these are linear in the size of the truss (`d`
constraint indices per node), unlike right inverses of the statics matrix.
Both conditions are sufficient, not necessary: some stable trusses need
Henneberg's type-II step; use a right inverse for those.

## References

* [L. Henneberg, *Die graphische Statik der starren Systeme*][henneberg1911graphische]
* [G. Laman, *On graphs and rigidity of plane skeletal structures*][laman1970graphs]

## Tags

Henneberg construction, method of joints, rigidity, assembly, certificate

## Summary

- Contents: assembly sequences (Henneberg type I, from the ground or relative to the rigid motions)
- Results: a valid sequence leaves **no mechanism**, hence carries every load; certificates linear
  in the truss size

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

open Matrix

namespace Englib

variable {n d : ℕ} {R : Type} [CommRing R]

namespace Mesh

variable (M : Mesh n d R)

/-- Elongation is linear in the displacement. -/
theorem elongation_sub_combination {D : ℕ} (u : Fin n → Fin d → R) (θ : Fin D → R)
    (b : Fin D → Fin n → Fin d → R) (e : Edge n) :
    M.elongation (fun i k => u i k - ∑ a, θ a * b a i k) e =
      M.elongation u e - ∑ a, θ a * M.elongation (b a) e := by
  simp only [elongation, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∑ a, θ a * (M.delta e k * (b a e.v k - b a e.u k)) =
      ∑ a, M.delta e k * (θ a * b a e.v k) - ∑ a, M.delta e k * (θ a * b a e.u k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h]
  simp only [mul_sub, Finset.mul_sum]
  ring

/-- An assembly sequence (see the module docstring). -/
structure Assembly where
  /-- When each node is placed. -/
  rank : Fin n → ℕ
  /-- The `d` constraints of each node: a member, or a direction. -/
  cons : Fin n → Fin d → Fin M.numElements ⊕ Fin d
  /-- Left inverse of each node's constraint matrix. -/
  inv : Fin n → Matrix (Fin d) (Fin d) R

namespace Assembly

variable {M}

/-- Constraint matrix of node `v`: one row per constraint, the member
direction or the unit vector of the direction. -/
def row (A : M.Assembly) (v : Fin n) : Matrix (Fin d) (Fin d) R := fun i =>
  match A.cons v i with
  | .inl j => M.delta (M.elem j)
  | .inr k => Pi.single k 1

/-- A constraint may hold node `v`: a member from `v` to an earlier node, or
a fixed direction of `v`. -/
def Admissible (A : M.Assembly) (fixed : Fin n → Fin d → Prop) (v : Fin n) :
    Fin M.numElements ⊕ Fin d → Prop
  | .inl j => ((M.elem j).u = v ∧ A.rank (M.elem j).v < A.rank v) ∨
      ((M.elem j).v = v ∧ A.rank (M.elem j).u < A.rank v)
  | .inr k => fixed v k

variable {fixed : Fin n → Fin d → Prop} [∀ i k, Decidable (fixed i k)]

instance (A : M.Assembly) (v : Fin n) (c : Fin M.numElements ⊕ Fin d) :
    Decidable (A.Admissible fixed v c) := by
  cases c <;> unfold Admissible <;> infer_instance

/-- Node `v` is held: admissible constraints with a checked left inverse. -/
def NodeValid (A : M.Assembly) (fixed : Fin n → Fin d → Prop) (v : Fin n) : Prop :=
  (∀ i, A.Admissible fixed v (A.cons v i)) ∧ A.inv v * A.row v = 1

instance [DecidableEq R] (A : M.Assembly) (v : Fin n) : Decidable (A.NodeValid fixed v) := by
  unfold NodeValid; infer_instance

/-- Every node is held. -/
def Valid (A : M.Assembly) (fixed : Fin n → Fin d → Prop) : Prop := ∀ v, A.NodeValid fixed v

instance [DecidableEq R] (A : M.Assembly) : Decidable (A.Valid fixed) := by
  unfold Valid; infer_instance

omit [∀ i k, Decidable (fixed i k)] in
/-- A displacement that stretches no member, vanishes on the fixed directions
and at all earlier nodes satisfies every constraint of `v`. -/
theorem row_mulVec_eq_zero (A : M.Assembly) {v : Fin n}
    (hv : ∀ i, A.Admissible fixed v (A.cons v i)) {u : Fin n → Fin d → R}
    (hel : ∀ j, M.elongation u (M.elem j) = 0) (hfix : ∀ i k, fixed i k → u i k = 0)
    (hprev : ∀ w, A.rank w < A.rank v → u w = 0) : A.row v *ᵥ u v = 0 := by
  funext i
  have hadm := hv i
  simp only [Matrix.mulVec, Pi.zero_apply, row]
  revert hadm
  cases A.cons v i with
  | inl j =>
    intro hadm
    have h := hel j
    simp only [Mesh.elongation] at h
    rcases hadm with ⟨hu', hr⟩ | ⟨hv', hr⟩
    · rw [hprev _ hr, hu'] at h
      simp only [Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
      exact h
    · rw [hprev _ hr, hv'] at h
      simp only [Pi.zero_apply, sub_zero] at h
      exact h
  | inr k =>
    intro hadm
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hfix v k hadm

omit [∀ i k, Decidable (fixed i k)] in
/-- **A valid assembly leaves no free displacement**: one that stretches no
member and vanishes on the fixed directions is zero (any commutative ring). -/
theorem Valid.eq_zero {A : M.Assembly} (hA : A.Valid fixed) {u : Fin n → Fin d → R}
    (hel : ∀ j, M.elongation u (M.elem j) = 0) (hfix : ∀ i k, fixed i k → u i k = 0) :
    u = 0 := by
  suffices h : ∀ N, ∀ v, A.rank v < N → u v = 0 from
    funext fun v => h _ v (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
  | succ N ih =>
    intro v hv
    have hrow := A.row_mulVec_eq_zero (hA v).1 hel hfix fun w hw => ih w (by omega)
    have h1 : A.inv v * A.row v = 1 := (hA v).2
    calc u v = (A.inv v * A.row v) *ᵥ u v := by rw [h1, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, hrow, mulVec_zero]

end Assembly

/-- A rigid base: `D` displacement fields (`modes`) and `D` base directions
(`base`), with a claimed inverse of the `D × D` matrix of mode values at the
base directions. -/
@[nolint unusedArguments]
structure RigidBase (M : Mesh n d R) (D : ℕ) where
  /-- Displacement fields claimed to stretch no member (e.g. rigid motions). -/
  modes : Fin D → Fin n → Fin d → R
  /-- Base directions `(node, direction)`. -/
  base : Fin D → Fin n × Fin d
  /-- Claimed right inverse of `baseMatrix`. -/
  baseInv : Matrix (Fin D) (Fin D) R

namespace RigidBase

variable {M} {D : ℕ}

/-- Entry `(c, a)`: mode `a` at base direction `c`. -/
def baseMatrix (F : M.RigidBase D) : Matrix (Fin D) (Fin D) R :=
  fun c a => F.modes a (F.base c).1 (F.base c).2

/-- The base directions, as a predicate. -/
def Fixed (F : M.RigidBase D) (i : Fin n) (k : Fin d) : Prop := ∃ c, F.base c = (i, k)

instance (F : M.RigidBase D) (i : Fin n) (k : Fin d) : Decidable (F.Fixed i k) := by
  unfold Fixed; infer_instance

/-- The modes stretch no member and the base matrix has the claimed inverse. -/
def Valid (F : M.RigidBase D) : Prop :=
  (∀ a j, M.elongation (F.modes a) (M.elem j) = 0) ∧ F.baseMatrix * F.baseInv = 1

instance [DecidableEq R] (F : M.RigidBase D) : Decidable F.Valid := by
  unfold Valid; infer_instance

/-- **Every displacement that stretches no member is a combination of the
modes**, given an assembly of the free truss relative to the base. -/
theorem Valid.eq_combination {F : M.RigidBase D} (hF : F.Valid) {A : M.Assembly}
    (hA : A.Valid F.Fixed) {u : Fin n → Fin d → R} (hel : ∀ j, M.elongation u (M.elem j) = 0) :
    ∃ θ : Fin D → R, ∀ i k, u i k = ∑ a, θ a * F.modes a i k := by
  let ub : Fin D → R := fun c => u (F.base c).1 (F.base c).2
  let θ := F.baseInv *ᵥ ub
  refine ⟨θ, ?_⟩
  have hz := hA.eq_zero (u := fun i k => u i k - ∑ a, θ a * F.modes a i k)
    (fun j => by
      rw [M.elongation_sub_combination, hel j]
      simp only [hF.1 _ j, mul_zero, Finset.sum_const_zero, sub_zero])
    (fun i k ⟨c, hc⟩ => by
      have hb : (F.baseMatrix *ᵥ θ) c = ub c := by
        simp only [θ, mulVec_mulVec, hF.2, one_mulVec]
      simp only [baseMatrix, mulVec, dotProduct] at hb
      rw [sub_eq_zero]
      simp only [ub, hc] at hb
      rw [← hb]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _)
  intro i k
  exact sub_eq_zero.1 (congrFun (congrFun hz i) k)

end RigidBase

end Mesh

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- **Assembly from the ground**: if every node is held by supports and
earlier nodes, the truss has no nonzero mechanism. -/
theorem eq_zero_of_assembly {A : M.Assembly} (hA : A.Valid B.Restrained)
    {u : Fin n → Fin d → R} (hu : B.IsMechanism u) : u = 0 :=
  hA.eq_zero hu.2 hu.1

/-- Support matrix of a rigid base: entry `(s, a)` is mode `a` at restrained
direction `s`. -/
def supportMatrix {D : ℕ} (F : M.RigidBase D) : Matrix B.RDOF (Fin D) R :=
  fun s a => F.modes a s.1.1 s.1.2

/-- **Assembly with a rigid base**: if the free truss is assembled relative to
the base and the supports stop every combination of the modes (left inverse
`L` of the support matrix), the truss has no nonzero mechanism. -/
theorem eq_zero_of_rigidBase {D : ℕ} {F : M.RigidBase D} (hF : F.Valid) {A : M.Assembly}
    (hA : A.Valid F.Fixed) {L : Matrix (Fin D) B.RDOF R} (hL : L * B.supportMatrix F = 1)
    {u : Fin n → Fin d → R} (hu : B.IsMechanism u) : u = 0 := by
  obtain ⟨θ, hθ⟩ := hF.eq_combination hA hu.2
  have hs : B.supportMatrix F *ᵥ θ = 0 := by
    funext s
    have := hu.1 _ _ s.2
    rw [hθ] at this
    simp only [supportMatrix, mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h0 : θ = 0 := by
    calc θ = (L * B.supportMatrix F) *ᵥ θ := by rw [hL, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, hs, mulVec_zero]
  funext i k
  simp [hθ, h0]

variable {K : Type} [Field K] {M : Mesh n d K} {B : Boundary M}

/-- A truss assembled from the ground carries every load. -/
theorem loadCarrying_of_assembly {A : M.Assembly} (hA : A.Valid B.Restrained) :
    B.LoadCarrying :=
  (B.loadCarrying_iff_no_mechanism).2 fun _ hu => B.eq_zero_of_assembly hA hu

/-- A truss assembled with a rigid base stopped by the supports carries every
load. -/
theorem loadCarrying_of_rigidBase {D : ℕ} {F : M.RigidBase D} (hF : F.Valid)
    {A : M.Assembly} (hA : A.Valid F.Fixed) {L : Matrix (Fin D) B.RDOF K}
    (hL : L * B.supportMatrix F = 1) : B.LoadCarrying :=
  (B.loadCarrying_iff_no_mechanism).2 fun _ hu => B.eq_zero_of_rigidBase hF hA hL hu

/-- **Assembly with a rigid base, some support rows**: as `loadCarrying_of_rigidBase`, with the
left inverse `L` taken over a family `f` of restrained directions (any of them, in any order,
repeats allowed) instead of all of them. -/
theorem loadCarrying_of_rigidBase_rows {D : ℕ} {F : M.RigidBase D} (hF : F.Valid)
    {A : M.Assembly} (hA : A.Valid F.Fixed) {ι : Type} [Fintype ι] (f : ι → B.RDOF)
    {L : Matrix (Fin D) ι K} (hL : L * (B.supportMatrix F).submatrix f id = 1) :
    B.LoadCarrying := by
  refine (B.loadCarrying_iff_no_mechanism).2 fun u hu => ?_
  obtain ⟨θ, hθ⟩ := hF.eq_combination hA hu.2
  have hs : (B.supportMatrix F).submatrix f id *ᵥ θ = 0 := by
    funext t
    have := hu.1 _ _ (f t).2
    rw [hθ] at this
    simp only [supportMatrix, submatrix_apply, id, mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h0 : θ = 0 := by
    calc θ = (L * (B.supportMatrix F).submatrix f id) *ᵥ θ := by rw [hL, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, hs, mulVec_zero]
  funext i k
  simp [hθ, h0]

end Boundary

/-! ### The checker's definitions over `ℚ` (`Defs`) are the model's -/

section Bridges

variable {n d : ℕ} {M : Mesh n d ℚ}

/-- The checker's `elongationQ` (over `ℚ`, in `Defs`) is `elongation`. -/
theorem Mesh.elongationQ_eq (M : Mesh n d ℚ) (u : Fin n → Fin d → ℚ) (e : Edge n) :
    M.elongationQ u e = M.elongation u e := by
  simp only [Mesh.elongationQ, Mesh.elongation, List.sum_ofFn, Mesh.delta, Pi.sub_apply]

namespace Mesh.AssemblyQ

/-- The model's assembly sequence. -/
def toAssembly (A : M.AssemblyQ) : M.Assembly := ⟨A.rank, A.cons, A.inv⟩

/-- The checker's `row` is the model's. -/
theorem row_eq (A : M.AssemblyQ) (v : Fin n) : A.toAssembly.row v = MatQ.asMat (A.row v) := by
  funext i k
  simp only [Assembly.row, row, toAssembly, MatQ.asMat]
  cases A.cons v i <;> simp [Mesh.delta, Pi.single_apply]

/-- The checker's `Admissible` is the model's. -/
theorem admissible_iff (A : M.AssemblyQ) (fixed : Fin n → Fin d → Prop) (v : Fin n)
    (c : Fin M.numElements ⊕ Fin d) :
    A.Admissible fixed v c ↔ A.toAssembly.Admissible fixed v c := by
  cases c <;> rfl

/-- **The checker's `Valid` is the model's.** -/
theorem valid_iff (A : M.AssemblyQ) {fixed : Fin n → Fin d → Prop} :
    A.Valid fixed ↔ A.toAssembly.Valid fixed := by
  constructor
  · intro h v
    obtain ⟨h1, h2⟩ := h v (MatQ.LawfulEnum.complete v)
    refine ⟨fun i => (A.admissible_iff _ _ _).1 (h1 i (MatQ.LawfulEnum.complete i)), ?_⟩
    have h3 := MatQ.same_iff.1 h2
    rw [MatQ.mul_eq, MatQ.one_eq] at h3
    rw [A.row_eq]
    exact h3
  · intro h v _
    refine ⟨fun i _ => (A.admissible_iff _ _ _).2 ((h v).1 i), MatQ.same_iff.2 ?_⟩
    rw [MatQ.mul_eq, MatQ.one_eq]
    have h3 := (h v).2
    rw [A.row_eq] at h3
    exact h3

end Mesh.AssemblyQ

namespace Mesh.RigidBaseQ

variable {D : ℕ}

/-- The model's rigid base. -/
def toRigidBase (F : M.RigidBaseQ D) : M.RigidBase D := ⟨F.modes, F.base, F.baseInv⟩

/-- **The checker's `Valid` is the model's.** -/
theorem valid_iff (F : M.RigidBaseQ D) : F.Valid ↔ F.toRigidBase.Valid := by
  simp only [Valid, RigidBase.Valid, toRigidBase, M.elongationQ_eq, MatQ.same_iff, MatQ.mul_eq,
    MatQ.one_eq, MatQ.LawfulEnum.complete, forall_const]
  rfl

end Mesh.RigidBaseQ

namespace Boundary

variable (B : Boundary M)

/-- The checker's `numRestraintsQ` (in `Defs`) is `numRestraints`. -/
theorem numRestraintsQ_eq : B.numRestraintsQ = B.numRestraints := by
  rw [numRestraintsQ, numRestraints, MatQ.card_filter_eq_countP]

/-- The checker's `IsMechanismQ` (in `Defs`) is `IsMechanism`. -/
theorem isMechanismQ_iff (u : Fin n → Fin d → ℚ) : B.IsMechanismQ u ↔ B.IsMechanism u := by
  simp only [IsMechanismQ, IsMechanism, M.elongationQ_eq, MatQ.LawfulEnum.complete,
    forall_const, ← imp_iff_not_or]

/-- The checker's `staticsQ` (in `Defs`) is an entry of the statics matrix, with the reaction
columns taken from the restrained directions `rd`. -/
theorem staticsQ_eq {r : ℕ} (rd : Fin r → Fin n × Fin d)
    (hr : ∀ t, B.Restrained (rd t).1 (rd t).2) (p : Fin n × Fin d)
    (c : Fin M.numElements ⊕ Fin r) :
    M.staticsQ rd p c = B.staticsMatrix p (Sum.map id (fun t => ⟨rd t, hr t⟩) c) := by
  cases c with
  | inl j =>
    simp only [Mesh.staticsQ, staticsMatrix, Sum.map_inl, id, Matrix.fromCols_apply_inl,
      Mesh.eqMatrix, Mesh.contribQ, Mesh.contrib, Pi.add_apply,
      apply_ite (fun f : Fin d → ℚ => f p.2), Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.zero_apply]
  | inr t =>
    simp only [Mesh.staticsQ, staticsMatrix, Sum.map_inr, Matrix.fromCols_apply_inr,
      reactMatrix]

end Boundary

end Bridges

end Englib
