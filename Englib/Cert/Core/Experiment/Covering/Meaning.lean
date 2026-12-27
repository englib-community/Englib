/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Experiment.Covering
public import Englib.Core.Experiment.Covering

/-!
# What a verified `covering-array` certificate proves

The meaning of `Englib.Cert.Core.Experiment.Covering`, apart so that the checker runs without
Mathlib. A factor and its levels are given by their numbers.

## Main statements

* `Cert.VerifiedCovering.covered`: **every combination of levels of `t` factors is in a test, or in
  no permitted test, or listed as not covered**.
* `Cert.VerifiedCovering.isComplete`: without such a list, the plan has every possible combination.
* `Cert.VerifiedCovering.le_length`: **no plan of permitted tests that has them all is shorter than
  the bound given**.

## Tags

certificate, covering array, combinatorial testing
-/

@[expose] public section

open Finset

namespace Englib.Cert

open Englib.Covering

namespace VerifiedCovering

variable (V : VerifiedCovering)

/-- **Every combination of levels of `t` factors** (the factors `S`, the level `a j` of each) is in
a test, or in no permitted test at all, or holds one that the certificate lists as not covered. -/
theorem covered {S : Finset ℕ} (hS : S ⊆ range V.P.levels.size) (ht : #S = V.P.strength)
    {a : ℕ → ℕ} (ha : ∀ j ∈ S, a j < V.P.levels.getD j 0) :
    Covers V.P.tests S a ∨
      (∀ x, permitted V.P.levels V.P.forbidden x = true → ¬ ∀ j ∈ S, x.getD j 0 = a j) ∨
        ∃ d ∈ V.P.notCovered, ∀ q ∈ d, q.1 ∈ S ∧ a q.1 = q.2 :=
  Problem.covered V.ok (V.tally_eq ▸ V.complete) hS ht ha

/-- **A plan that lists nothing as not covered has every combination of `t` levels that some
permitted test has**, and all its tests are permitted. -/
theorem isComplete (h0 : V.P.notCovered = []) :
    IsComplete V.P.levels V.P.forbidden V.P.strength V.P.tests :=
  Problem.isComplete V.ok (V.tally_eq ▸ V.complete) h0

/-- **No plan of permitted tests with every possible combination has fewer than `n` tests.** -/
theorem le_length {F : List ℕ} {n : ℕ} (hb : V.P.atLeast = some (F, n)) {T : List (Array ℕ)}
    (hT : IsComplete V.P.levels V.P.forbidden V.P.strength T) : n ≤ T.length :=
  Problem.le_length V.ok hb hT

end VerifiedCovering

end Englib.Cert
