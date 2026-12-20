/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Mealy.Defs

/-!
# Mealy machines: equivalence and conformance

A Mealy machine reads inputs and emits one output per input: a protocol, the logic of a
controller, the behaviour of a piece of code seen from outside. Two machines are **equivalent**
when, from their initial states, every sequence of inputs gives the same outputs from both and
is allowed by both. A machine **conforms** to another when it gives the same outputs on every
sequence that the other allows: an implementation against its specification, a machine learned
from existing code against its model.

Either claim has a certificate: a relation between the states of the two machines that contains
the pair of initial states and is closed under the inputs, with equal outputs at every step (a
bisimulation, or for conformance a simulation over the inputs that the first machine allows).
The checker verifies one step from each pair, in time linear in the number of pairs times the
number of inputs; whatever found the relation (a product construction, a minimisation, a learning
algorithm) is not trusted.

## Main definitions

* `Mealy.Machine`, `Mealy.Machine.run`: a deterministic Mealy machine and the outputs of a
  sequence of inputs.
* `Mealy.Relation.check`: the check of a relation.

## Main statements

* `Mealy.Relation.equivalent`: **if the check passes for `equivalent`, every input sequence gives
  the same result from both initial states**: the same outputs, or not allowed by either.
* `Mealy.Relation.conforms`: **if it passes for `conforms`, every input sequence that the left
  machine allows gives the same outputs from the right one**.

## Implementation notes

The machines are explicit tables. Machines whose states carry bounded integers are better
compared as circuits, after reset (`logic-equivalence`), where an inductive invariant replaces
the list of pairs.

## Summary

- Contents: deterministic Mealy machines, bisimulations and simulations between two of them
- Results: **a relation closed under the inputs proves two machines equivalent, or one
  conforming to the other, for every sequence of inputs**
-/

@[expose] public section

namespace Englib

namespace Mealy

namespace Relation

variable {rel : Relation} {L R : Machine} {claim : Claim} {nI s₀ t₀ : Nat}

/-- A pair found by `has` is one of the pairs. -/
theorem has_lt {q : Nat × Nat} (h : rel.has q = true) :
    ∃ hk : rel.idx q < rel.pairs.size, rel.pairs[rel.idx q] = q := by
  simp only [has, beq_iff_eq] at h
  rw [Array.getElem?_eq_some_iff] at h
  exact h

/-- Every pair of a checked relation steps well on every input. -/
theorem stepOk_of_check (h : rel.check L R claim nI s₀ t₀ = true) {a b : Nat}
    (hab : rel.has (a, b) = true) {i : Nat} (hi : i < nI) :
    rel.stepOk L R claim a b i = true := by
  simp only [check, Bool.and_eq_true, Array.all_eq_true, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨hk, hq⟩ := has_lt hab
  have := h.2 (rel.idx (a, b)) hk i hi
  rwa [hq] at this

/-- **Bisimilar pairs**: from a pair of a relation checked for `equivalent`, every sequence of
inputs gives the same result. -/
theorem run_eq (h : rel.check L R .equivalent nI s₀ t₀ = true) :
    ∀ (is : List Nat) (a b : Nat), rel.has (a, b) = true → (∀ i ∈ is, i < nI) →
      L.run a is = R.run b is
  | [], _, _, _, _ => rfl
  | i :: is, a, b, hab, hi => by
    have hs := stepOk_of_check h hab (hi i (by simp))
    simp only [Machine.run]
    unfold stepOk at hs
    split at hs
    · next h₁ h₂ => rw [h₁, h₂]
    · next h₁ h₂ => simp at hs
    · next h₁ h₂ => simp at hs
    · next a' o₁ b' o₂ h₁ h₂ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      rw [h₁, h₂, hs.1]
      simp only
      rw [run_eq h is a' b' hs.2 fun j hj => hi j (by simp [hj])]

/-- **Similar pairs**: from a pair of a relation checked for `conforms`, every sequence of inputs
that the left machine allows gives the same outputs from the right one. -/
theorem run_le (h : rel.check L R .conforms nI s₀ t₀ = true) :
    ∀ (is : List Nat) (a b : Nat) (o : List Nat), rel.has (a, b) = true → (∀ i ∈ is, i < nI) →
      L.run a is = some o → R.run b is = some o
  | [], _, _, _, _, _, hL => hL
  | i :: is, a, b, o, hab, hi, hL => by
    have hs := stepOk_of_check h hab (hi i (by simp))
    simp only [Machine.run] at hL ⊢
    unfold stepOk at hs
    split at hs
    · next h₁ h₂ => rw [h₁] at hL; simp at hL
    · next h₁ h₂ => rw [h₁] at hL; simp at hL
    · next h₁ h₂ => simp at hs
    · next a' o₁ b' o₂ h₁ h₂ =>
      rw [h₁] at hL
      simp only at hL
      rw [h₂]
      simp only
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨o', hL', rfl⟩ := Option.map_eq_some_iff.1 hL
      rw [run_le h is a' b' o' hs.2 (fun j hj => hi j (by simp [hj])) hL', hs.1]
      rfl

/-- **If the check passes for `equivalent`, the two machines are equivalent**: from their
initial states, every sequence of the `nI` inputs gives the same outputs from both, or is not
allowed by either. -/
theorem equivalent (h : rel.check L R .equivalent nI s₀ t₀ = true) (is : List Nat)
    (hi : ∀ i ∈ is, i < nI) : L.run s₀ is = R.run t₀ is := by
  have h0 := h
  simp only [check, Bool.and_eq_true] at h0
  exact run_eq h is s₀ t₀ h0.1 hi

/-- **If the check passes for `conforms`, the right machine conforms to the left one**: every
sequence of the `nI` inputs that the left machine allows from its initial state gives the same
outputs from the right one. -/
theorem conforms (h : rel.check L R .conforms nI s₀ t₀ = true) (is : List Nat)
    (hi : ∀ i ∈ is, i < nI) {o : List Nat} (hL : L.run s₀ is = some o) :
    R.run t₀ is = some o := by
  have h0 := h
  simp only [check, Bool.and_eq_true] at h0
  exact run_le h is s₀ t₀ o h0.1 hi hL

end Relation

end Mealy

end Englib
