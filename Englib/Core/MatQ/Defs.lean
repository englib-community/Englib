/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init

/-!
# Matrices over `Rat` without Mathlib: definitions

What the checker computes with matrices, in core Lean. A matrix is a function `ι → κ → Rat`, the
same type as Mathlib's `Matrix ι κ ℚ`, so a checker can hand it to a model stated with Mathlib.
Its rows and columns are indexed by any type with a list of its elements (`MatQ.Enum`): `Fin n`,
and `α ⊕ β` for the blocks of a matrix (states first, then inputs). `Englib.Core.MatQ` proves
that every operation here is Mathlib's (`MatQ.mul_eq`, …).

A product of products recomputes the entries of the inner one each time they are read: store a
matrix that is read many times with `memo` (each entry computed once, `MatQ.memo_eq`).

Every entry is an exact fraction: nothing is rounded.
-/

@[expose] public section

namespace Englib

namespace MatQ

/-- A list of the elements of `ι`, to sum over them. `Englib.Core.MatQ` proves, for the
instances here, that it lists each element once. -/
class Enum (ι : Type) where
  /-- The elements, each once. -/
  elems : List ι

/-- `0, 1, …, n − 1`. -/
instance (n : Nat) : Enum (Fin n) := ⟨List.finRange n⟩

/-- The single element of `Unit`. -/
instance : Enum Unit := ⟨[()]⟩

/-- The elements of `α`, then those of `β`. -/
instance {α β : Type} [Enum α] [Enum β] : Enum (α ⊕ β) :=
  ⟨(Enum.elems : List α).map .inl ++ (Enum.elems : List β).map .inr⟩

variable {ι κ μ : Type} [Enum ι] [Enum κ] [Enum μ]

/-- Sum `Σᵢ f i` over the elements of `ι`. -/
def sum (f : ι → Rat) : Rat := ((Enum.elems : List ι).map f).sum

/-- Dot product `Σᵢ xᵢ yᵢ`. -/
def dot (x y : ι → Rat) : Rat := sum fun i => x i * y i

/-- Matrix product `(A B)ᵢⱼ = Σₗ Aᵢₗ Bₗⱼ`. -/
def mul (A : ι → κ → Rat) (B : κ → μ → Rat) : ι → μ → Rat :=
  fun i j => dot (A i) fun l => B l j

/-- Matrix-vector product `(A x)ᵢ = Σⱼ Aᵢⱼ xⱼ`. -/
def mulVec (A : ι → κ → Rat) (x : κ → Rat) : ι → Rat := fun i => dot (A i) x

/-- Transpose `(Aᵀ)ⱼᵢ = Aᵢⱼ`. -/
def transpose (A : ι → κ → Rat) : κ → ι → Rat := fun j i => A i j

/-- Diagonal matrix with diagonal `d`. -/
def diagonal [DecidableEq ι] (d : ι → Rat) : ι → ι → Rat := fun i j => if i = j then d i else 0

/-- The identity matrix. -/
def one [DecidableEq ι] : ι → ι → Rat := diagonal fun _ => 1

/-- Entrywise sum. -/
def add (A B : ι → κ → Rat) : ι → κ → Rat := fun i j => A i j + B i j

/-- Entrywise difference. -/
def sub (A B : ι → κ → Rat) : ι → κ → Rat := fun i j => A i j - B i j

/-- Entrywise negation. -/
def neg (A : ι → κ → Rat) : ι → κ → Rat := fun i j => -A i j

/-- Block matrix `[[A, B], [C, D]]`, rows of `A` first, then those of `C`. -/
def fromBlocks {ν : Type} (A : ι → κ → Rat) (B : ι → μ → Rat) (C : ν → κ → Rat)
    (D : ν → μ → Rat) : ι ⊕ ν → κ ⊕ μ → Rat
  | .inl i, .inl j => A i j
  | .inl i, .inr j => B i j
  | .inr i, .inl j => C i j
  | .inr i, .inr j => D i j

/-- Scalar multiple `c A`. -/
def smul (c : Rat) (A : ι → κ → Rat) : ι → κ → Rat := fun i j => c * A i j

/-- Quadratic form `xᵀ P x`. -/
def quad (P : ι → ι → Rat) (x : ι → Rat) : Rat := dot x (mulVec P x)

/-- Matrix over `Fin m × Fin n` read from its stored entries: the same matrix
(`MatQ.memo_eq`), but each entry is computed once, when `memo A` is evaluated, instead of each
time it is read. -/
def memo {m n : Nat} (A : Fin m → Fin n → Rat) : Fin m → Fin n → Rat :=
  let t : Array (Array Rat) := Array.ofFn fun i => Array.ofFn fun j => A i j
  fun i j => (t.getD i #[]).getD j 0

/-- Entry `(i, j)` of `L · diag(D) · Lᵀ`: `Σₖ Lᵢₖ Dₖ Lⱼₖ`. -/
def ldl (L : ι → ι → Rat) (D : ι → Rat) : ι → ι → Rat :=
  fun i j => dot (fun l => L i l * D l) (L j)

/-- Two matrices are equal entry by entry, on the listed elements (decidable, unlike equality
of functions). -/
def Same (A B : ι → κ → Rat) : Prop :=
  ∀ i ∈ (Enum.elems : List ι), ∀ j ∈ (Enum.elems : List κ), A i j = B i j

instance (A B : ι → κ → Rat) : Decidable (Same A B) := by
  unfold Same; infer_instance

/-- Every listed entry of `d` is `≥ 0`. -/
def Nonneg (d : ι → Rat) : Prop := ∀ i ∈ (Enum.elems : List ι), 0 ≤ d i

instance (d : ι → Rat) : Decidable (Nonneg d) := by
  unfold Nonneg; infer_instance

/-- An `LDLᵀ` certificate that `M` is positive semidefinite: `M = L · diag(D) · Lᵀ` and
`D ≥ 0`. It is Mathlib-stated `Englib.PSDCert` (`MatQ.psdCert_iff`). -/
def PSDCert (M L : ι → ι → Rat) (D : ι → Rat) : Prop :=
  Same M (ldl L D) ∧ Nonneg D

instance (M L : ι → ι → Rat) (D : ι → Rat) : Decidable (PSDCert M L D) := by
  unfold PSDCert; infer_instance

end MatQ

end Englib
