/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Range of validity: definitions

The definitions of `Englib.Core.Validity` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Validity

/-- Named parameters. -/
abbrev Point := List (String × Rat)

/-- Parameter `n` with value `v` lies between two tests. -/
def Between (tests : List Point) (n : String) (v : Rat) : Prop :=
  (∃ t ∈ tests, ∃ x ∈ t, x.1 = n ∧ x.2 ≤ v) ∧ ∃ t ∈ tests, ∃ x ∈ t, x.1 = n ∧ v ≤ x.2

instance (tests : List Point) (n : String) (v : Rat) : Decidable (Between tests n v) := by
  unfold Between; infer_instance

/-- **In range**: the application has parameters, each between two tests, and
gives every parameter that any test records. -/
def InHull (tests : List Point) (a : Point) : Prop :=
  a ≠ [] ∧ (∀ x ∈ a, Between tests x.1 x.2) ∧ ∀ t ∈ tests, ∀ x ∈ t, ∃ y ∈ a, y.1 = x.1

instance (tests : List Point) (a : Point) : Decidable (InHull tests a) := by
  unfold InHull; infer_instance

end Validity

/-- A model with a range of validity. -/
structure ValidatedModel (X : Type) where
  /-- The formula. Use `predict`, which asks for the range. -/
  formula : X → Rat
  /-- The range of validity. -/
  Valid : X → Prop
  /-- Largest relative overprediction inside the range: the real value is at
  least `formula x * (1 - error)`. -/
  error : Rat

namespace ValidatedModel

variable {X : Type} (m : ValidatedModel X)

/-- **Prediction, only with a proof that `x` is in range.** -/
def predict (x : X) (_ : m.Valid x) : Rat := m.formula x

/-- The model is right, within its error, inside its range. Evidence. -/
def Correct (real : X → Rat) : Prop := ∀ x, m.Valid x → m.formula x * (1 - m.error) ≤ real x

end ValidatedModel

end Englib
