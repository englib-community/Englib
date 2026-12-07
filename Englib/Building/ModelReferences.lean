/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.List.Basic
import Mathlib.Order.Basic

/-!
# Building models: references that hold together, and a load path to the ground

A building information model (BIM) is full of references from one element to another: an
element sits on a storey, a door or a window is hosted by a wall, a beam is supported by
columns. Two checks an engineer makes on data exported from the model:

* the **references hold together**: each one points to an element that exists and has the right
  kind (a storey is a storey; a host can host); a hosted element is on the same storey as its
  host; an element is supported only by structural elements;
* every structural element has a **load path to a foundation**: following "supported by" from
  the element, one reaches a foundation.

The model numbers the elements. For the load path, the reader numbers them so that every
structural element that is not a foundation is supported by a structural element numbered
before it (the reader finds such a numbering, or names an element with no load path).

## Main definitions

* `ModelRefs.Model`, `Model.refsOk`, `Model.loadPathOk`.
* `Model.Grounded`: a chain of supports from an element down to a foundation.

## Main statements

* `Model.storey_ok`, `Model.host_ok`, `Model.support_ok`: **the references hold together**.
* `Model.grounded`: **every structural element has a load path to a foundation**.

## Implementation notes

This checks the shape of the model only: that a load path exists, not that it is strong
enough (that is the job of the structural analysis), nor that the elements are placed where
the references say (see the `clash` kind for overlaps).

## Tags

BIM, IFC, references, load path, foundation, graph
-/

namespace Englib

namespace ModelRefs

/-- A building model: `n` elements. -/
structure Model where
  /-- Number of elements. -/
  n : ℕ
  /-- The element is a storey (a level of the building). -/
  isStorey : ℕ → Bool
  /-- The element can host others (for example a wall or a slab). -/
  canHost : ℕ → Bool
  /-- The storey the element is on, if given. -/
  storey : ℕ → Option ℕ
  /-- The element that hosts it (for a door or a window: the wall), if any. -/
  host : ℕ → Option ℕ
  /-- The element is structural (load-bearing). -/
  struct : ℕ → Bool
  /-- The element is a foundation. -/
  found : ℕ → Bool
  /-- The elements that support it. -/
  sup : ℕ → List ℕ

namespace Model

variable (M : Model)

/-- The check of the references of element `k`. -/
def refOk (k : ℕ) : Bool :=
  (match M.storey k with
    | some s => decide (s < M.n) && M.isStorey s
    | none => true) &&
  (match M.host k with
    | some h => decide (h < M.n) && M.canHost h && M.storey h == M.storey k
    | none => true) &&
  (M.sup k).all fun j => decide (j < M.n) && M.struct j

/-- Every element's references hold together. -/
def refsOk : Bool := (List.range M.n).all M.refOk

/-- Foundations are structural, and every other structural element is supported by a
structural element numbered before it. -/
def loadPathOk : Bool :=
  (List.range M.n).all fun k =>
    (!M.found k || M.struct k) &&
      (!M.struct k || M.found k || (M.sup k).any fun j => decide (j < k) && M.struct j)

/-- A load path from element `k` down to a foundation. -/
inductive Grounded : ℕ → Prop
  /-- A foundation is grounded. -/
  | found {k : ℕ} : M.found k = true → Grounded k
  /-- An element supported by a grounded element is grounded. -/
  | step {k j : ℕ} : j ∈ M.sup k → Grounded j → Grounded k

variable {M}

/-- What `refsOk` gives for element `k`. -/
theorem refOk_of (h : M.refsOk = true) {k : ℕ} (hk : k < M.n) : M.refOk k = true := by
  simp only [refsOk, List.all_eq_true, List.mem_range] at h
  exact h k hk

/-- **A storey reference points to a storey.** -/
theorem storey_ok (h : M.refsOk = true) {k s : ℕ} (hk : k < M.n) (hs : M.storey k = some s) :
    s < M.n ∧ M.isStorey s = true := by
  have := refOk_of h hk
  simp only [refOk, hs, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

/-- **A host exists, can host, and is on the same storey as what it hosts.** -/
theorem host_ok (h : M.refsOk = true) {k j : ℕ} (hk : k < M.n) (hj : M.host k = some j) :
    j < M.n ∧ M.canHost j = true ∧ M.storey j = M.storey k := by
  have := refOk_of h hk
  simp only [refOk, hj, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.2.1.1, this.1.2.1.2, this.1.2.2⟩

/-- **Only structural elements support others.** -/
theorem support_ok (h : M.refsOk = true) {k j : ℕ} (hk : k < M.n) (hj : j ∈ M.sup k) :
    j < M.n ∧ M.struct j = true := by
  have := refOk_of h hk
  simp only [refOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact this.2 j hj

/-- **Every structural element has a load path to a foundation.** -/
theorem grounded (h : M.loadPathOk = true) {k : ℕ} (hk : k < M.n) (hs : M.struct k = true) :
    M.Grounded k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    simp only [loadPathOk, List.all_eq_true, List.mem_range] at h
    have hk' := (Bool.and_eq_true _ _ ▸ h k hk).2
    simp only [hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hk'
    rcases hk' with hf | ⟨j, hj, hjk, hjs⟩
    · exact .found hf
    · exact .step hj (ih j hjk (by omega) hjs)

end Model

end ModelRefs

end Englib
