/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Truss.Mesh.Defs

/-!
# Supports and boundary conditions: definitions

The definitions of `Englib.Civil.Truss.Boundary` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

/-- A support at `node` restraining the DOFs flagged in `restrained`. -/
structure Support (n d : Nat) where
  /-- The supported node. -/
  node : Fin n
  /-- Which translational DOFs are restrained. -/
  restrained : Fin d → Bool
  /-- A support restrains at least one DOF. -/
  nontrivial : ∃ k, restrained k = true

namespace Support

variable {n d : Nat}

/-- Pinned support: all `d` translations restrained (requires `d > 0`). -/
def pinned (i : Fin n) (hd : 0 < d) : Support n d :=
  ⟨i, fun _ => true, ⟨⟨0, hd⟩, rfl⟩⟩

/-- Roller restraining only DOF `k`. -/
def roller (i : Fin n) (k : Fin d) : Support n d :=
  ⟨i, fun j => decide (j = k), ⟨k, by simp⟩⟩

end Support

variable {n d : Nat} {R : Type}

/-- Boundary conditions for a mesh `M`. -/
structure Boundary (M : Mesh n d R) where
  /-- The supports. -/
  supports : List (Support n d)
  /-- There is at least one support. -/
  nonempty : supports ≠ []
  /-- Every supported node belongs to some element. -/
  attached : ∀ s ∈ supports, M.graph.Attached s.node

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- DOF `k` of node `i` is restrained by some support. -/
def Restrained (i : Fin n) (k : Fin d) : Prop :=
  ∃ s ∈ B.supports, s.node = i ∧ s.restrained k = true

instance (i : Fin n) (k : Fin d) : Decidable (B.Restrained i k) :=
  inferInstanceAs (Decidable (∃ s ∈ B.supports, _))

end Boundary

/-- Checked constructor for external data. -/
def Boundary.mk? (M : Mesh n d R) (supports : List (Support n d)) : Option (Boundary M) :=
  if h₁ : supports ≠ [] then
    if h₂ : ∀ s ∈ supports, M.graph.Attached s.node then some ⟨supports, h₁, h₂⟩ else none
  else none

end Englib

