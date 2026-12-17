/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ListChain.Defs
public import Mathlib.Data.List.Chain

/-!
# Chains in a list

A list is a chain for a relation `R` when each element is related to the next one: points sorted
by increasing abscissa, rows of a table sorted by increasing key. `List.IsChain` states it;
`isChainB` tests it without Mathlib, so that a checker can run the test.

## Main statements

* `isChainB_iff`: **the test is `List.IsChain`**.

## Tags

list, chain, sorted

## Summary

- Contents: a test that each element of a list is related to the next
- Results: **the test is `List.IsChain`**
-/

@[expose] public section

namespace Englib

/-- **The test is `List.IsChain`**: `isChainB` with `decide ∘ R` is `true` exactly when the list
is a chain for `R`. -/
theorem isChainB_iff {α : Type} (R : α → α → Prop) [DecidableRel R] :
    ∀ l : List α, isChainB (fun a b => decide (R a b)) l = true ↔ l.IsChain R
  | [] => by simp [isChainB]
  | [_] => by simp [isChainB]
  | a :: b :: rest => by
    simp [isChainB, List.isChain_cons_cons, isChainB_iff R (b :: rest)]

end Englib
