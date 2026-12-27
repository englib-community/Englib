/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Share.Defs
public import Mathlib.Tactic.Lemma
public import Std.Data.HashMap.Lemmas

/-!
# A function mapped over an array, its equal results kept once

The rows of a convolution hold the same few lists of weights, thousands of times. `Share.map` gives
`xs.map f`, but computes `f` once for the elements that a quick test finds the same, and gives them
one object in memory. A key (a hash) says which earlier element to compare with, so a bad key costs
time, not correctness.

## Main definitions

* `Share.map`: the function over the array, with shared results.

## Main statements

* `Share.map_eq`: **it is `Array.map`**, when the elements called the same have equal results.

## Tags

hash consing, sharing, memory, performance, checker

## Summary

- Contents: a function over an array, its equal results computed and kept once
- Results: **equal to the plain map**, whatever the keys
-/

@[expose] public section
universe u v

namespace Englib

namespace Share

variable {α : Type u} {β : Type v} {same : α → α → Bool} {key : α → UInt64} {f : α → β}

/-- What is kept for an element is its result. -/
def Kept (f : α → β) (m : Std.HashMap UInt64 (α × β)) : Prop :=
  ∀ (k : UInt64) (p : α × β), m[k]? = some p → p.2 = f p.1

/-- The results kept are those of `f`, and each element adds its own. -/
lemma next_spec (h : ∀ a b, same a b = true → f a = f b)
    {st : Std.HashMap UInt64 (α × β) × Array β} (hs : Kept f st.1)
    (a : α) : Kept f (next same key f st a).1 ∧
      (next same key f st a).2 = st.2.push (f a) := by
  have new : Kept f (st.1.insert (key a) (a, f a)) := by
    intro k p hp
    rw [Std.HashMap.getElem?_insert] at hp
    split at hp
    · obtain rfl := Option.some.inj hp; rfl
    · exact hs k p hp
  unfold next
  dsimp only
  cases hk : st.1[key a]? with
  | none => exact ⟨new, rfl⟩
  | some p =>
    dsimp only
    split
    · next hq => exact ⟨hs, by rw [hs _ p hk, h a p.1 hq]⟩
    · exact ⟨new, rfl⟩

/-- **`Share.map` is `Array.map`**, when the elements called the same have equal results. -/
theorem map_eq (h : ∀ a b, same a b = true → f a = f b) (xs : Array α) :
    map same key f xs = xs.map f := by
  have all : ∀ (l : List α) (st : Std.HashMap UInt64 (α × β) × Array β),
      Kept f st.1 →
        (l.foldl (next same key f) st).2 = st.2 ++ (l.map f).toArray := by
    intro l
    induction l with
    | nil => intro st _; simp
    | cons a l ih =>
      intro st hs
      obtain ⟨h1, h2⟩ := next_spec (key := key) h hs a
      rw [List.foldl_cons, ih _ h1, h2]
      simp
  unfold map
  rw [← Array.foldl_toList, all _ _ (fun _ _ h => by simp at h)]
  apply Array.toList_inj.1
  simp

end Share

end Englib
