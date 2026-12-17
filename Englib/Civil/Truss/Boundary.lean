/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Truss.Boundary.Defs
public import Mathlib.Data.Fintype.Prod
public import Englib.Civil.Truss.Mesh

/-!
# Supports and boundary conditions

A support restrains a non-empty subset of a node's translational degrees of
freedom (DOFs). `Boundary M` packages a non-empty support list where every
supported node is attached to at least one element of the mesh `M`.

## Main definitions

* `Support n d`, with `Support.pinned` and `Support.roller`.
* `Boundary M`, `Boundary.mk?`; `Boundary.Restrained i k` (decidable);
  `Boundary.numRestraints`, the number `r` of distinct restrained DOFs.
* `Boundary.MaxwellCount`: Maxwell's counting condition `m + r ≥ d·n`.

## Main statements

* `Boundary.exists_restrained`, `Boundary.numRestraints_pos`: at least one
  DOF is restrained.

## Implementation notes

`MaxwellCount` is a necessary, not sufficient, condition for a pin-jointed
truss to carry every load; its necessity is proved in
`Englib.Civil.Truss.Statics`.

## References

* [J. C. Maxwell, *On the calculation of the equilibrium and stiffness of
  frames*][maxwell1864frames]

## Tags

support, boundary condition, restraint, Maxwell's rule

## Summary

- Contents: `Support`, `Boundary`, Maxwell count
- Results: at least one restraint

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Support

variable {n d : ℕ}

end Support

variable {n d : ℕ} {R : Type}

namespace Boundary

variable {M : Mesh n d R} (B : Boundary M)

/-- Total number of distinct restrained DOFs `r`. -/
def numRestraints : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin d => B.Restrained p.1 p.2).card

/-- At least one DOF is restrained (consequence of `nonempty` + `nontrivial`). -/
theorem exists_restrained : ∃ i k, B.Restrained i k := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ B.nonempty
  obtain ⟨k, hk⟩ := s.nontrivial
  exact ⟨s.node, k, s, hs, rfl, hk⟩

/-- `r ≥ 1`. -/
theorem numRestraints_pos : 0 < B.numRestraints := by
  obtain ⟨i, k, h⟩ := B.exists_restrained
  exact Finset.card_pos.2 ⟨(i, k), by simp [h]⟩

/-- Maxwell's counting condition `m + r ≥ d · n`. -/
def MaxwellCount : Prop := d * n ≤ M.numElements + B.numRestraints

instance : Decidable B.MaxwellCount := inferInstanceAs (Decidable (_ ≤ _))

end Boundary

end Englib
