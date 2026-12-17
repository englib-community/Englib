/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Graph

/-!
# Structural meshes: definitions

The definitions of `Englib.Civil.Truss.Mesh` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

/-- A node-element mesh in `d` dimensions with exact coordinates in `R`. -/
structure Mesh (n d : Nat) (R : Type) where
  /-- Coordinates of each node. -/
  coords : Fin n → Fin d → R
  /-- Element connectivity (each element joins distinct node indices). -/
  graph : FinGraph n
  /-- No element joins two nodes at the same position. -/
  nondegenerate : ∀ e ∈ graph.edges, coords e.u ≠ coords e.v

namespace Mesh

variable {n d : Nat} {R : Type}

/-- The element list. -/
abbrev elements (M : Mesh n d R) : List (Edge n) := M.graph.edges

/-- Number of elements. -/
abbrev numElements (M : Mesh n d R) : Nat := M.elements.length

/-- The `j`-th element. -/
abbrev elem (M : Mesh n d R) (j : Fin M.numElements) : Edge n := M.elements.get j

section Ring

end Ring

end Mesh

end Englib
