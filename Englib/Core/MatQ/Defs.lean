/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Matrices over `Rat` without Mathlib: they are Mathlib's: definitions

The definitions of `Englib.Core.MatQ` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace MatQ

/-- A list of the elements of `ι`, to sum over them, with the position of each element in it.
`Englib.Core.MatQ` proves, for the instances here, that it lists each element once, at its
position. -/
class Enum (ι : Type) where
  /-- The elements, each once. -/
  elems : List ι
  /-- The position of an element in `elems`. -/
  pos : ι → Nat

/-- `0, 1, …, n − 1`. -/
instance (n : Nat) : Enum (Fin n) := ⟨List.finRange n, Fin.val⟩

/-- The single element of `Unit`. -/
instance : Enum Unit := ⟨[()], fun _ => 0⟩

/-- The elements of `α`, then those of `β`. -/
instance {α β : Type} [Enum α] [Enum β] : Enum (α ⊕ β) :=
  let k := (Enum.elems : List α).length
  ⟨(Enum.elems : List α).map .inl ++ (Enum.elems : List β).map .inr,
    Sum.elim Enum.pos fun b => k + Enum.pos b⟩

/-- The pairs `(a, b)`, `a` first, then `b`, in the order of each list. -/
instance {α β : Type} [Enum α] [Enum β] : Enum (α × β) :=
  let k := (Enum.elems : List β).length
  ⟨(Enum.elems : List α).flatMap fun a => (Enum.elems : List β).map (a, ·),
    fun p => Enum.pos p.1 * k + Enum.pos p.2⟩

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

/-- The entries of a matrix, each computed once. -/
def entries (A : ι → κ → Rat) : Array (Array Rat) :=
  (Enum.elems : List ι).toArray.map fun i => (Enum.elems : List κ).toArray.map (A i)

/-- The matrix with these entries (0 where there is none). -/
def ofEntries (t : Array (Array Rat)) : ι → κ → Rat :=
  fun i j => (t.getD (Enum.pos i) #[]).getD (Enum.pos j) 0

/-- A matrix read from its stored entries: the same matrix (`MatQ.memo_eq`), but each entry is
computed once, when `memo A` is evaluated, instead of each time it is read.

The compiler gives a function that returns a matrix the two indices as arguments, and then runs
all of its body at each read, a `memo` in it included. So `memo`, and every definition of a matrix
that uses it, is `@[macro_inline]`: its body is put where the matrix is used, and the entries are
stored there, once. -/
@[macro_inline] def memo (A : ι → κ → Rat) : ι → κ → Rat := ofEntries (entries A)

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

namespace Englib

namespace MatQ

/-- The list `Enum.elems` has each element of `ι` exactly once, at the position `Enum.pos`. -/
class LawfulEnum (ι : Type) [Enum ι] : Prop where
  /-- No element twice. -/
  nodup : (Enum.elems : List ι).Nodup
  /-- Every element. -/
  complete : ∀ i : ι, i ∈ (Enum.elems : List ι)
  /-- Each element at its position. -/
  pos_spec : ∀ i : ι, (Enum.elems : List ι)[Enum.pos i]? = some i

instance (n : Nat) : LawfulEnum (Fin n) :=
  ⟨List.nodup_finRange n, List.mem_finRange, fun i => by simp [Enum.pos, Enum.elems]⟩

variable {ι κ μ : Type}

end MatQ

end Englib
