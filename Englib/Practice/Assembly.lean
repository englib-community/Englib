/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Fintype.Basic

/-!
# Assembly order, and what must come off to reach a part

Some parts are in the way of others: a cover is in the way of the pump under it. So the pump
must go in before the cover, and the cover must come off before the pump.

Given which part is in the way of which, this module checks:
* an *assembly order*: every part goes in before the parts that are in its way;
* for maintenance, the parts that must come off to reach a given part: enough to free it
  (every part in the way of one of them is in the list too), and all needed (each is in the
  way through a chain of parts).

## Main definitions

* `Assembly.Plan`: the parts and which is in the way of which.
* `Assembly.Plan.OrderOk`: a position for each part, all different, respecting every link.
* `Assembly.Plan.MustGo`: the parts that must come off to reach a target.
* `Assembly.Plan.Closed`, `Assembly.Plan.Found`: what the checker checks for a removal list.

## Main statements

* `Assembly.Plan.OrderOk.injective`, `Assembly.Plan.OrderOk.before`: **the order puts each
  part in once, and every part before the parts in its way.**
* `Assembly.Plan.mustGo_mem`: **a closed list holds every part that must come off.**
* `Assembly.Plan.found_mustGo`: **each part of a found list must come off.**

## Implementation notes

Only the order of parts is modelled: not the room to move a part in or out, nor tools.

## Tags

assembly, disassembly, maintenance, precedence, topological order
-/

namespace Englib.Assembly

/-- `n` parts and the links between them. -/
structure Plan (n : ℕ) where
  /-- Link `(a, b)`: part `b` is in the way of part `a`. So `a` goes in before `b`, and `b`
  comes off before `a`. -/
  blocks : Array (Fin n × Fin n)

namespace Plan

variable {n : ℕ} (P : Plan n)

/-- **An assembly order**: `pos i` is the step at which part `i` goes in, and `ord` lists the
part at each step. Each part's step leads back to it, and every part goes in before the parts in
its way. -/
def OrderOk (pos ord : Fin n → Fin n) : Prop :=
  (∀ i, ord (pos i) = i) ∧ ∀ e ∈ P.blocks.toList, pos e.1 < pos e.2

instance (pos ord : Fin n → Fin n) : Decidable (P.OrderOk pos ord) := by
  unfold OrderOk; infer_instance

variable {P}

/-- **Two parts never share a step.** -/
theorem OrderOk.injective {pos ord : Fin n → Fin n} (h : P.OrderOk pos ord) :
    Function.Injective pos := fun i j hij => by
  rw [← h.1 i, ← h.1 j, hij]

/-- **Every part goes in before the parts in its way.** -/
theorem OrderOk.before {pos ord : Fin n → Fin n} (h : P.OrderOk pos ord) {a b : Fin n}
    (hab : (a, b) ∈ P.blocks.toList) : pos a < pos b :=
  h.2 _ hab

variable (P)

/-- **The parts that must come off to reach `t`**: `t` itself, and every part in the way of one
that must come off. -/
inductive MustGo (t : Fin n) : Fin n → Prop
  /-- The target. -/
  | self : MustGo t t
  /-- A part in the way of one that must come off. -/
  | blocker {a b : Fin n} : MustGo t a → (a, b) ∈ P.blocks.toList → MustGo t b

/-- A list of parts (as a flag per part) that holds the target and, with each part, every part
in its way. -/
def Closed (S : Fin n → Bool) (t : Fin n) : Prop :=
  S t = true ∧ ∀ e ∈ P.blocks.toList, S e.1 = true → S e.2 = true

instance (S : Fin n → Bool) (t : Fin n) : Decidable (P.Closed S t) := by
  unfold Closed; infer_instance

/-- Each part of the list other than the target has a link `edge i` from an earlier part of the
list (`rank` says which is earlier). -/
def Found (S : Fin n → Bool) (t : Fin n) (rank : Fin n → ℕ) (edge : Fin n → ℕ) : Prop :=
  ∀ i, S i = true → i = t ∨ match P.blocks[edge i]? with
    | some (a, b) => b = i ∧ S a = true ∧ rank a < rank i
    | none => False

instance (S : Fin n → Bool) (t : Fin n) (rank : Fin n → ℕ) (edge : Fin n → ℕ) :
    Decidable (P.Found S t rank edge) := by
  unfold Found
  haveI : ∀ i, Decidable (match P.blocks[edge i]? with
      | some (a, b) => b = i ∧ S a = true ∧ rank a < rank i
      | none => False) := fun i => by
    cases P.blocks[edge i]? with
    | none => exact inferInstance
    | some ab => exact inferInstance
  infer_instance

variable {P}

/-- **A closed list holds every part that must come off**: removing its parts (latest first)
frees the target. -/
theorem mustGo_mem {S : Fin n → Bool} {t i : Fin n} (hS : P.Closed S t) (h : P.MustGo t i) :
    S i = true := by
  induction h with
  | self => exact hS.1
  | blocker _ hab ih => exact hS.2 _ hab ih

/-- **Each part of a found list must come off.** -/
theorem found_mustGo {S : Fin n → Bool} {t : Fin n} {rank : Fin n → ℕ} {edge : Fin n → ℕ}
    (hF : P.Found S t rank edge) : ∀ (k : ℕ) (i : Fin n), rank i ≤ k → S i = true →
      P.MustGo t i := by
  intro k
  induction k with
  | zero =>
    intro i hr hi
    rcases hF i hi with rfl | h
    · exact .self
    · cases he : P.blocks[edge i]? with
      | none => rw [he] at h; exact h.elim
      | some ab =>
        rw [he] at h
        obtain ⟨_, _, hlt⟩ := h
        omega
  | succ k ih =>
    intro i hr hi
    rcases hF i hi with rfl | h
    · exact .self
    · cases he : P.blocks[edge i]? with
      | none => rw [he] at h; exact h.elim
      | some ab =>
        rw [he] at h
        obtain ⟨hb, ha, hlt⟩ := h
        have hmem : (ab.1, i) ∈ P.blocks.toList := by
          rw [← hb]
          exact Array.mem_toList_iff.2 (Array.mem_of_getElem? he)
        exact .blocker (ih ab.1 (by omega) ha) hmem

end Plan

end Englib.Assembly
