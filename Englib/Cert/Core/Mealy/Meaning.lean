/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Mealy
public import Englib.Core.Mealy

/-!
# Mealy machines: what a verified certificate means

The theorems about verified `mealy-equivalence` certificates, apart from the checker so that
the checker runs without them.

## Main statements

* `Cert.VerifiedMealyEquivalence.equivalent`, `Cert.VerifiedMealyEquivalence.conforms`.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Mealy

/-- **The two machines are equivalent**: from their initial states, every sequence of inputs
gives the same outputs from both, or is allowed by neither. -/
theorem VerifiedMealyEquivalence.equivalent (V : VerifiedMealyEquivalence)
    (h : V.claim = .equivalent) (is : List Nat) (hi : ∀ i ∈ is, i < V.nI) :
    V.L.run V.s₀ is = V.R.run V.t₀ is := by
  have ok := V.ok
  rw [h] at ok
  exact Relation.equivalent ok is hi

/-- **The right machine conforms to the left one**: every sequence of inputs that the left
machine allows gives the same outputs from the right one. -/
theorem VerifiedMealyEquivalence.conforms (V : VerifiedMealyEquivalence)
    (h : V.claim = .conforms) (is : List Nat) (hi : ∀ i ∈ is, i < V.nI) {o : List Nat}
    (hL : V.L.run V.s₀ is = some o) : V.R.run V.t₀ is = some o := by
  have ok := V.ok
  rw [h] at ok
  exact Relation.conforms ok is hi hL

end Englib.Cert
