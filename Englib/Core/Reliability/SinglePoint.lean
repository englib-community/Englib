/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Reliability.FaultTree
public import Englib.Core.Reliability.SinglePoint.Defs

/-!
# Single points of failure in a fault tree

A *single point of failure* is a basic event (a pump stops, a cable breaks) that causes the top
event (the accident) on its own, with everything else working. A design that must survive any
single failure (the *single failure criterion*) has none.

## Main definitions

* `FaultTree.occurs s t`: whether the tree's event happens when the basic events `i` with
  `s i = true` happen, and no others.
* `FaultTree.alone i t`: whether event `i` alone causes `t`.
* `FaultTree.singlePoints t`: the basic events of `t` that cause it alone.

## Main statements

* `FaultTree.occurs_iff`: `occurs` agrees with the tree's event (`FaultTree.event`).
* `FaultTree.alone_iff`: **`alone i t` exactly when every outcome where `i` happens and no
  other basic event does is in the top event.**
* `FaultTree.mem_singlePoints`: the list holds exactly the basic events of the tree that cause it
  alone.

## Implementation notes

Only basic events of the tree are listed: an event that is not in the tree causes nothing.
`occurs (fun _ => false) t` says whether the top event happens with *no* failure at all (an
"at least 0 of" gate). Finding the single points evaluates the tree once per basic event: the
cost is the number of events times the size of the tree.

## Tags

single point of failure, single failure criterion, fault tree, redundancy

## Summary

- Contents: single points of failure in a fault tree
- Results: **an event listed causes the top event alone; with the claim, none does**
-/

@[expose] public section

namespace Englib.FaultTree

section Agree

variable {Ω : Type*} (E : ℕ → Set Ω) (s : ℕ → Bool) (ω : Ω)

mutual
/-- **`occurs` agrees with the tree's event**, at an outcome `ω` where basic event `i` happens
exactly when `s i`. -/
theorem occurs_iff (hs : ∀ i, s i = true ↔ ω ∈ E i) :
    ∀ t : FaultTree, occurs s t = true ↔ ω ∈ event E t
  | basic i => by simp [occurs, event, hs]
  | and a b => by
    simp [occurs, event, occurs_iff hs a, occurs_iff hs b]
  | or a b => by
    simp [occurs, event, occurs_iff hs a, occurs_iff hs b]
  | vote k ts => by simp only [occurs, event]; exact occursV_iff hs k ts

/-- The same for the inputs of a vote gate. -/
theorem occursV_iff (hs : ∀ i, s i = true ↔ ω ∈ E i) :
    ∀ (k : ℕ) (ts : Inputs), occursV s k ts = true ↔ ω ∈ voteEv E k ts
  | 0, _ => by simp [occursV, voteEv]
  | k + 1, .nil => by simp [occursV, voteEv]
  | k + 1, .cons t r => by
    have ht := occurs_iff hs t
    have h1 := occursV_iff hs k r
    have h2 := occursV_iff hs (k + 1) r
    by_cases o : occurs s t = true
    · have : ω ∈ event E t := ht.1 o
      simp [occursV, voteEv, o, this, h1]
    · have : ω ∉ event E t := fun m => o (ht.2 m)
      simp [occursV, voteEv, o, this, h2]
end

end Agree

/-- **`alone i t` exactly when the top event happens at every outcome where `i` happens and no
other basic event does** (for any such outcome: they all agree). -/
theorem alone_iff {Ω : Type*} (E : ℕ → Set Ω) (ω : Ω) (i : ℕ)
    (hω : ∀ j, ω ∈ E j ↔ j = i) (t : FaultTree) :
    alone i t = true ↔ ω ∈ event E t :=
  occurs_iff E (· == i) ω (fun j => by simp [hω]) t

/-- **The list holds exactly the basic events of the tree that cause it alone.** -/
theorem mem_singlePoints {t : FaultTree} {i : ℕ} :
    i ∈ singlePoints t ↔ i ∈ t.leaves ∧ alone i t = true := by
  simp [singlePoints, List.mem_filter, List.mem_eraseDups]

end Englib.FaultTree
