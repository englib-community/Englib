/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Stability of a loaded structure: definitions

The definitions of `Englib.Core.Structure.Stability` that the checker runs (see there for what
they mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Stability

open MatQ

variable {n : Nat}

/-- An `LDLᵀ` certificate of positive definiteness, `M = L D Lᵀ` with `L` unit lower triangular
and `D > 0`: the model's `LDLCert` over `Rat` (`ldlCertQ_iff`); written by hand. -/
def LDLCertQ (M L : Fin n → Fin n → Rat) (D : Fin n → Rat) : Prop :=
  Same M (ldl L D) ∧ (∀ i, 0 < D i) ∧ (∀ i j : Fin n, i < j → L i j = 0) ∧ ∀ i, L i i = 1

instance (M L : Fin n → Fin n → Rat) (D : Fin n → Rat) : Decidable (LDLCertQ M L D) := by
  unfold LDLCertQ; infer_instance

end Stability

end Englib
