/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Rank of each new item among the earlier ones: definitions

A search tree that keeps the number of items under each node, so that the rank of a new item
among those already seen takes time logarithmic in their number. The theorems are in
`Englib.Core.RankTree`. This file has no Mathlib, so that a checker can run it.

The order is a Bool comparison `lt`. The tree is kept balanced by weight (S. Adams, *Efficient
sets: a balancing act*, 1993); the balance is not proved, only that it never changes the
answers: a wrong balance would make the search slow, not wrong.
-/

@[expose] public section

universe u

namespace Englib

/-- A search tree whose nodes keep the number of items under them. -/
inductive RankTree (α : Type u) where
  /-- No item. -/
  | nil : RankTree α
  /-- An item, the smaller ones on the left, the larger ones on the right, and how many items
  there are in all. -/
  | node (size : Nat) (left : RankTree α) (item : α) (right : RankTree α) : RankTree α

namespace RankTree

variable {α : Type u}

/-- The recorded number of items. -/
def size : RankTree α → Nat
  | nil => 0
  | node s _ _ _ => s

/-- The items from left to right. -/
def toList : RankTree α → List α
  | nil => []
  | node _ l a r => l.toList ++ a :: r.toList

/-- A node with its number of items computed from its two sides. -/
def mk (l : RankTree α) (a : α) (r : RankTree α) : RankTree α :=
  node (l.size + r.size + 1) l a r

/-- A side may hold at most this many times the items of the other one (the parameter `Δ` of
weight-balanced trees; it changes the speed only). -/
def maxRatio : Nat := 3

/-- Below this ratio of the inner to the outer part a single rotation is enough (the parameter
`Γ` of weight-balanced trees; it changes the speed only). -/
def rotationRatio : Nat := 2

/-- Move items from a heavy right side to the left one. -/
def rotateLeft (l : RankTree α) (a : α) : RankTree α → RankTree α
  | nil => mk l a nil
  | node _ nil b r => mk (mk l a nil) b r
  | node _ (node s x c y) b r =>
    if s < rotationRatio * r.size then mk (mk l a (node s x c y)) b r
    else mk (mk l a x) c (mk y b r)

/-- Move items from a heavy left side to the right one. -/
def rotateRight (a : α) (r : RankTree α) : RankTree α → RankTree α
  | nil => mk nil a r
  | node _ l b nil => mk l b (mk nil a r)
  | node _ l b (node s x c y) =>
    if s < rotationRatio * l.size then mk l b (mk (node s x c y) a r)
    else mk (mk l b x) c (mk y a r)

/-- A node with the same items, rebalanced when one side is much heavier. -/
def balance (l : RankTree α) (a : α) (r : RankTree α) : RankTree α :=
  if l.size + r.size ≤ 1 then mk l a r
  else if maxRatio * l.size < r.size then rotateLeft l a r
  else if maxRatio * r.size < l.size then rotateRight a r l
  else mk l a r

/-- Add an item. -/
def insert (lt : α → α → Bool) (x : α) : RankTree α → RankTree α
  | nil => mk nil x nil
  | node _ l a r => if lt x a then balance (l.insert lt x) a r else balance l a (r.insert lt x)

/-- How many items of the tree are below `x`; `none` when `x` is already there (neither below
nor above some item met on the way). -/
def rank? (lt : α → α → Bool) (x : α) : RankTree α → Option Nat
  | nil => some 0
  | node _ l a r =>
    if lt x a then l.rank? lt x
    else if lt a x then (r.rank? lt x).map (· + (l.size + 1))
    else none

end RankTree

end Englib
