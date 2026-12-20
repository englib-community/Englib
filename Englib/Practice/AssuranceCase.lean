/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init

/-!
# Assurance cases in the Goal Structuring Notation

An assurance case argues that a system meets its claims. In the Goal Structuring Notation (GSN
Community Standard, Version 3, SCSC-141C, Assurance Case Working Group of the Safety-Critical
Systems Club, May 2021, licensed CC BY 4.0), an argument is a graph of six kinds of element
(goals, strategies, solutions, contexts, assumptions, justifications; clause 1:2.1.1) linked by
two relationships, *SupportedBy* and *InContextOf* (clause 1:2.1.3).

This file encodes the core rules of the notation (Part 1, section 1:2) that a program can check:

* the connections Table 1:2-2 permits: a goal is supported by goals, strategies or solutions, a
  strategy by goals; a goal or a strategy is in the context of contexts, assumptions or
  justifications;
* no goal supports itself, directly or not (clause 1:2.2.2): the checker gives each element a
  rank that falls along every SupportedBy link;

and one rule of completeness, Englib's and not the standard's (which allows undeveloped
elements, Table 1:2-1): every goal and strategy is supported, and every solution refers to
evidence that passes.

## Main definitions

* `AssuranceCase.Element`: the six kinds of element.
* `AssuranceCase.Case`: the elements, their links, which solutions have passing evidence and the
  ranks.
* `AssuranceCase.Case.check`: the check, element by element.
* `AssuranceCase.Case.Supports`: one element supports another through one or more SupportedBy
  links.

## Main statements

* `AssuranceCase.Case.no_self_support`: **no element supports itself** (clause 1:2.2.2).
* `AssuranceCase.Case.reaches_evidence`: **every goal and strategy is supported, down a chain of
  SupportedBy links, by a solution whose evidence passes**.
* `AssuranceCase.Case.ends_in_evidence`: **every chain of SupportedBy links that cannot go further
  ends at a solution whose evidence passes**: no line of the argument stops at a bare claim.
* `AssuranceCase.Case.context_ends`: an element linked by InContextOf has no link of its own, so
  no element provides its own context (clause 1:2.2.2).

## Implementation notes

The check is about the structure of the argument. It does not say that a goal is true, that a
strategy's inference is sound, that the evidence is enough for the claim (clause 1:2.2.8 makes
that the argument's assertion, for people to judge), nor that the statements follow the language
rules of section 1:2.3. The extensions of Part 1 (patterns, modules, confidence arguments,
dialectic) are not covered.

## Tags

assurance case, safety case, goal structuring notation, GSN, argument, evidence

## Summary

- Contents: GSN assurance cases (core notation): permitted links, no circular support
- Results: **every goal is supported, down every line of the argument, by passing evidence**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.AssuranceCase

/-- The six core elements of GSN (clause 1:2.1.1, Table 1:2-1). A goal presents a claim, a
strategy the inference between a goal and its supporting goals, a solution a reference to an
evidence item; a context, an assumption and a justification give contextual information, an
intentionally unsubstantiated statement and a rationale. -/
inductive Element where
  /-- A claim. -/
  | goal
  /-- The inference between a goal and its supporting goals. -/
  | strategy
  /-- A reference to an evidence item. -/
  | solution
  /-- Contextual information. -/
  | context
  /-- An intentionally unsubstantiated statement. -/
  | assumption
  /-- A statement of rationale. -/
  | justification
  deriving DecidableEq, Repr, Inhabited

namespace Element

/-- The SupportedBy connections Table 1:2-2 permits: goal to goal, goal to strategy, goal to
solution, strategy to goal. -/
def supports : Element → Element → Bool
  | .goal, .goal | .goal, .strategy | .goal, .solution | .strategy, .goal => true
  | _, _ => false

/-- The InContextOf connections Table 1:2-2 permits: from a goal or a strategy to a context, an
assumption or a justification. -/
def inContext : Element → Element → Bool
  | .goal, .context | .goal, .assumption | .goal, .justification => true
  | .strategy, .context | .strategy, .assumption | .strategy, .justification => true
  | _, _ => false

/-- A goal or a strategy: an element that must be supported. -/
def argues : Element → Bool
  | .goal | .strategy => true
  | _ => false

end Element

/-- An argument: element `i` (`i < kind.size`) has a kind, the elements it is supported by and
in the context of (by index), whether it is a solution whose evidence passes, and a rank. -/
structure Case where
  /-- The kind of each element. -/
  kind : Array Element
  /-- The elements each one is supported by. -/
  support : Array (List Nat)
  /-- The elements each one is in the context of. -/
  context : Array (List Nat)
  /-- Whether each element is a solution whose evidence passes. -/
  shown : Array Bool
  /-- A rank, which must fall along every SupportedBy link (computed by the checker). -/
  rank : Array Nat

namespace Case

variable (c : Case)

/-- The number of elements. -/
def n : Nat := c.kind.size

/-- The kind of element `i` (a context out of range). -/
def kindAt (i : Nat) : Element := c.kind.getD i .context

/-- The elements `i` is supported by. -/
def below (i : Nat) : List Nat := c.support.getD i []

/-- The elements `i` is in the context of. -/
def around (i : Nat) : List Nat := c.context.getD i []

/-- The rank of `i`. -/
def rankAt (i : Nat) : Nat := c.rank.getD i 0

/-- Whether `i` is a solution whose evidence passes. -/
def shownAt (i : Nat) : Bool := c.shown.getD i false

/-- One SupportedBy link from `i` to `j` is permitted and lowers the rank. -/
def linkOk (i j : Nat) : Bool :=
  decide (j < c.n) && (c.kindAt i).supports (c.kindAt j) && decide (c.rankAt j < c.rankAt i)

/-- **The check of one element**: its SupportedBy and InContextOf links are permitted (Table
1:2-2) and lower the rank, a goal or a strategy is supported, a solution has passing
evidence. -/
def elementOk (i : Nat) : Bool :=
  (c.below i).all (c.linkOk i) &&
    (c.around i).all (fun j => decide (j < c.n) && (c.kindAt i).inContext (c.kindAt j)) &&
    (!(c.kindAt i).argues || !(c.below i).isEmpty) &&
    (c.kindAt i != .solution || c.shownAt i)

/-- **The check**, element by element. -/
def check : Bool := (List.range c.n).all c.elementOk

/-- `Supports i j`: `i` is supported by `j` through one or more SupportedBy links. -/
inductive Supports : Nat → Nat → Prop
  /-- One link. -/
  | link {i j : Nat} : j ∈ c.below i → Supports i j
  /-- A link, then more. -/
  | step {i j k : Nat} : j ∈ c.below i → Supports j k → Supports i k

variable {c}

/-- A checked case passes the check of each of its elements. -/
theorem elementOk_of (h : c.check = true) {i : Nat} (hi : i < c.n) : c.elementOk i = true := by
  simp only [check, List.all_eq_true, List.mem_range] at h
  exact h i hi

/-- In a checked case, each SupportedBy link of an element is permitted and lowers the rank. -/
theorem link_of (h : c.check = true) {i j : Nat} (hi : i < c.n) (hj : j ∈ c.below i) :
    c.linkOk i j = true := by
  have := elementOk_of h hi
  simp only [elementOk, Bool.and_eq_true, List.all_eq_true] at this
  exact this.1.1.1 j hj

/-- Along a chain of SupportedBy links, the rank falls and the elements are in range. -/
theorem Supports.rank_lt (h : c.check = true) {i j : Nat} (hs : c.Supports i j)
    (hi : i < c.n) : j < c.n ∧ c.rankAt j < c.rankAt i := by
  induction hs with
  | link hj =>
    have := link_of h hi hj
    simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.2⟩
  | step hj _ ih =>
    have := link_of h hi hj
    simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at this
    have := ih this.1.1
    omega

/-- **No element supports itself**, directly or through other elements (clause 1:2.2.2). -/
theorem no_self_support (h : c.check = true) {i : Nat} (hi : i < c.n) : ¬ c.Supports i i :=
  fun hs => by have := hs.rank_lt h hi; omega

/-- The last link of a chain starts from an element in range. -/
theorem Supports.last (h : c.check = true) {i j : Nat} (hs : c.Supports i j) (hi : i < c.n) :
    ∃ m, m < c.n ∧ j ∈ c.below m := by
  induction hs with
  | link hj => exact ⟨_, hi, hj⟩
  | step hj _ ih =>
    have := link_of h hi hj
    simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ih this.1.1

/-- The target of a permitted SupportedBy link is a goal, a strategy or a solution. -/
theorem target_kind {a b : Element} (h : a.supports b = true) :
    b.argues = true ∨ b = .solution := by
  cases a <;> cases b <;> simp_all [Element.supports, Element.argues]

/-- **Every goal and strategy is supported, down a chain of SupportedBy links, by a solution
whose evidence passes** (and a solution is its own evidence). -/
theorem reaches_evidence (h : c.check = true) {i : Nat} (hi : i < c.n)
    (hk : (c.kindAt i).argues = true ∨ c.kindAt i = .solution) :
    ∃ j, (j = i ∨ c.Supports i j) ∧ c.kindAt j = .solution ∧ c.shownAt j = true := by
  have he := elementOk_of h hi
  simp only [elementOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at he
  rcases hk with ha | hs
  · rcases he.1.2 with hn | hne
    · simp_all
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    have hl := link_of h hi hj
    simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨k, hk, hks, hkv⟩ := reaches_evidence h hl.1.1 (target_kind hl.1.2)
    refine ⟨k, Or.inr ?_, hks, hkv⟩
    rcases hk with rfl | hk
    · exact .link hj
    · exact .step hj hk
  · rcases he.2 with hn | hv
    · simp_all
    · exact ⟨i, Or.inl rfl, hs, hv⟩
termination_by c.rankAt i
decreasing_by
  simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at hl
  exact hl.2

/-- **Every chain of SupportedBy links that cannot go further ends at a solution whose evidence
passes**: no line of the argument stops at a goal or a strategy. -/
theorem ends_in_evidence (h : c.check = true) {i j : Nat} (hi : i < c.n) (hs : c.Supports i j)
    (hend : c.below j = []) : c.kindAt j = .solution ∧ c.shownAt j = true := by
  have hj : j < c.n := (hs.rank_lt h hi).1
  -- `j` is the target of a link, so a goal, a strategy or a solution
  have hk : (c.kindAt j).argues = true ∨ c.kindAt j = .solution := by
    obtain ⟨m, hm, hl⟩ := hs.last h hi
    have := link_of h hm hl
    simp only [linkOk, Bool.and_eq_true] at this
    exact target_kind this.1.2
  have he := elementOk_of h hj
  simp only [elementOk, hend, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_nil] at he
  rcases hk with ha | hs'
  · rcases he.1.2 with hn | hn <;> simp_all
  · rcases he.2 with hn | hv
    · simp_all
    · exact ⟨hs', hv⟩

/-- **An element linked by InContextOf has no link of its own** (it is a context, an assumption
or a justification), so no element provides its own context, directly or not (clause
1:2.2.2). -/
theorem context_ends (h : c.check = true) {i j : Nat} (hi : i < c.n) (hj : j ∈ c.around i) :
    j < c.n ∧ c.below j = [] ∧ c.around j = [] := by
  have he := elementOk_of h hi
  simp only [elementOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  obtain ⟨hjn, hctx⟩ := he.1.1.2 j hj
  have hk : ∀ x, (c.kindAt j).supports x = false ∧ (c.kindAt j).inContext x = false := by
    intro x
    cases ha : c.kindAt i <;> cases hb : c.kindAt j <;> rw [ha, hb] at hctx <;>
      cases x <;> simp_all [Element.inContext, Element.supports]
  have hej := elementOk_of h hjn
  simp only [elementOk, Bool.and_eq_true, List.all_eq_true, linkOk,
    (hk _).1, (hk _).2, Bool.false_and, Bool.and_false] at hej
  refine ⟨hjn, ?_, ?_⟩
  · cases hb : c.below j with
    | nil => rfl
    | cons x _ => exact absurd (hej.1.1.1 x (by simp [hb])) Bool.false_ne_true
  · cases hb : c.around j with
    | nil => rfl
    | cons x _ => exact absurd (hej.1.1.2 x (by simp [hb])) Bool.false_ne_true

end Case

end Englib.AssuranceCase
