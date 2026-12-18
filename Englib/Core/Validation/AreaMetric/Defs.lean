/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Validation metric: the area between distributions: definitions

The definitions of `Englib.Core.Validation.AreaMetric` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section
universe u

namespace Englib

namespace AreaMetric

/-- The empirical distribution of the samples `xs` at `x`: the fraction of samples at most `x`
(right-continuous; Oberkampf and Roy 2010, Eqs. (12.50)–(12.51)). `0` for an empty list. -/
def ecdf (xs : List Rat) (x : Rat) : Rat := (xs.countP (fun a => decide (a ≤ x)) : Rat) / xs.length

/-- The pieces `(b, c)` between consecutive breakpoints of `b :: rest`. -/
def pieces : Rat → List Rat → List (Rat × Rat)
  | _, [] => []
  | b, c :: rest => (b, c) :: pieces c rest

/-- The last breakpoint of `b :: rest`. -/
def lastOf : Rat → List Rat → Rat
  | b, [] => b
  | _, c :: rest => lastOf c rest

/-- The breakpoints `b :: rest` fit the samples `all`: the pieces are nonempty, no sample lies
strictly inside one, and the samples lie between the first and the last breakpoint. -/
def Breaks (all : List Rat) (b : Rat) (rest : List Rat) : Prop :=
  (∀ p ∈ pieces b rest, p.1 < p.2) ∧ (∀ p ∈ pieces b rest, ∀ a ∈ all, a ≤ p.1 ∨ p.2 ≤ a) ∧
    ∀ a ∈ all, b ≤ a ∧ a ≤ lastOf b rest

instance (all : List Rat) (b : Rat) (rest : List Rat) : Decidable (Breaks all b rest) := by
  unfold Breaks; infer_instance

/-- The distance from `s` to the band `[fl, fu]`. Over `Rat`, the model's `gap` (`gapQ_eq`);
written by hand. -/
def gapQ (fl fu s : Rat) : Rat := max 0 (max (s - fu) (fl - s))

/-- The area as a sum over the pieces: `Σ (c − b) · gap` at `b`, exact. The model's `areaSum`
(`areaSumQ_eq`); written by hand. -/
def areaSumQ (lo hi ys : List Rat) (b : Rat) (rest : List Rat) : Rat :=
  ((pieces b rest).map fun p => (p.2 - p.1) * gapQ (ecdf hi p.1) (ecdf lo p.1) (ecdf ys p.1)).sum

end AreaMetric

end Englib

