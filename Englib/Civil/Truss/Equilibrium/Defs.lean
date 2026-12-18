/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Truss.Boundary.Defs

/-!
# Static equilibrium of pin-jointed trusses: definitions

The definitions of `Englib.Civil.Truss.Equilibrium` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

variable {n d : Nat} {R : Type}

namespace Boundary

variable [Zero R] {M : Mesh n d R} (B : Boundary M)

/-- Reactions only act on restrained DOFs. -/
def Admissible (r : Fin n → Fin d → R) : Prop := ∀ i k, ¬ B.Restrained i k → r i k = 0

instance [DecidableEq R] (r : Fin n → Fin d → R) : Decidable (B.Admissible r) :=
  by unfold Admissible; infer_instance

end Boundary

/-- A complete static-equilibrium claim for a supported truss. -/
structure TrussSolution {M : Mesh n d R} (B : Boundary M) where
  /-- Force densities, one per element. -/
  q : Fin M.numElements → R
  /-- Applied nodal loads. -/
  P : Fin n → Fin d → R
  /-- Support reactions. -/
  r : Fin n → Fin d → R

namespace Mesh

variable (M : Mesh n d Rat)

/-- Force that element `e` (force density `qe`) exerts on node `i`, component `k`. Over `Rat`,
the model's `contrib` (`internalQ_eq`); written by hand. -/
def contribQ (e : Edge n) (qe : Rat) (i : Fin n) (k : Fin d) : Rat :=
  (if e.u = i then qe * (M.coords e.v k - M.coords e.u k) else 0) +
  (if e.v = i then qe * (M.coords e.u k - M.coords e.v k) else 0)

/-- Total internal (member) force on node `i`. Over `Rat`, the model's `internal`
(`internalQ_eq`); written by hand. -/
def internalQ (q : Fin M.numElements → Rat) (i : Fin n) : Fin d → Rat := fun k =>
  (List.ofFn fun j => M.contribQ (M.elem j) (q j) i k).sum

/-- Nodal equilibrium under force densities `q`, loads `P`, reactions `r`. Over `Rat`, the
model's `Equilibrium` (`EquilibriumQ_iff`); written by hand. -/
def EquilibriumQ (q : Fin M.numElements → Rat) (P r : Fin n → Fin d → Rat) : Prop :=
  ∀ i k, M.internalQ q i k + P i k + r i k = 0

instance (q : Fin M.numElements → Rat) (P r : Fin n → Fin d → Rat) :
    Decidable (M.EquilibriumQ q P r) := by
  unfold EquilibriumQ; infer_instance

end Mesh

namespace TrussSolution

variable {M : Mesh n d Rat} {B : Boundary M} (S : TrussSolution B)

/-- The solution is valid: nodal equilibrium and admissible reactions. Over `Rat`, the model's
`Valid` (`ValidQ_iff`); written by hand. -/
def ValidQ : Prop := M.EquilibriumQ S.q S.P S.r ∧ B.Admissible S.r

instance : Decidable S.ValidQ := by unfold ValidQ; infer_instance

end TrussSolution

end Englib
