/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Cnc.Defs
public import Englib.Core.Clearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A CNC program stays within the machine and clear of every obstacle

The moves of a program (`Englib.Manufacturing.Cnc.Defs`, `parse`) are checked against a machine, a
list of tools and some obstacles. This file says what it means, for every point of every move, and
proves that what the checker computes implies it.

## Main definitions

* `Move.Reach`: where the tip of the tool may be during a move: on the straight line for a cutting
  move, anywhere in the box of the two ends for a rapid move.
* `Tree.Holds`, `Cyl.Contains`: a point of a tree of prisms, and a point in a cylinder of the tool
  (open around the axis, closed in height).
* `Move.Allowed`, `Cyl.Clear`: the two claims.

## Main statements

* `checkMoves_sound`: if `checkMoves` says yes, then every move is allowed by the machine, its
  tool is in the list, and no cylinder of that tool contains a point of any obstacle (except the
  cutting part, which may enter the stock while it cuts or goes straight up).

## What this does not say

The program is what `parse` says it is; that a real controller reads it the same way is an
assumption. Positions are those of the programmed tool tip: the tool and its holder are the shapes
that the certificate lists, with nothing added for deflection, wear or the error of the machine.

## Summary

- Contents: the moves of a milling program against the travel of a machine and prisms of obstacles
- Results: **at every point of every move the tool is in the travel of the machine and touches no
  obstacle**; rapid moves are taken as the whole box of their ends

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Cnc

open Englib.Core.Clearance

/-- Where the tip of the tool may be during the move `m`, in micrometres: on the straight line
for a cutting move, anywhere in the box of the two ends for a rapid move (many machines move
the axes one after the other, or each at its own pace). -/
def Move.Reach (m : Move) (x y z : ℝ) : Prop :=
  (m.rapid = true ∧
    ((min m.a.x m.b.x : Int) : ℝ) ≤ x ∧ x ≤ ((max m.a.x m.b.x : Int) : ℝ) ∧
    ((min m.a.y m.b.y : Int) : ℝ) ≤ y ∧ y ≤ ((max m.a.y m.b.y : Int) : ℝ) ∧
    ((min m.a.z m.b.z : Int) : ℝ) ≤ z ∧ z ≤ ((max m.a.z m.b.z : Int) : ℝ)) ∨
  (m.rapid = false ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = m.a.x + s * (m.b.x - m.a.x) ∧
    y = m.a.y + s * (m.b.y - m.a.y) ∧ z = m.a.z + s * (m.b.z - m.a.z))

/-- A coordinate on the line from `a` to `c` lies between them. -/
lemma between (a c : Int) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((min a c : Int) : ℝ) ≤ a + s * (c - a) ∧ (a + s * (c - a) : ℝ) ≤ ((max a c : Int) : ℝ) := by
  have h1' : ((min a c : Int) : ℝ) ≤ a := by exact_mod_cast min_le_left a c
  have h2' : ((min a c : Int) : ℝ) ≤ c := by exact_mod_cast min_le_right a c
  have h3' : (a : ℝ) ≤ ((max a c : Int) : ℝ) := by exact_mod_cast le_max_left a c
  have h4' : (c : ℝ) ≤ ((max a c : Int) : ℝ) := by exact_mod_cast le_max_right a c
  constructor <;> nlinarith

/-- A place of the tip lies in the box of the two ends, on every axis. -/
lemma Move.Reach.box {m : Move} {x y z : ℝ} (h : m.Reach x y z) :
    ((min m.a.x m.b.x : Int) : ℝ) ≤ x ∧ x ≤ ((max m.a.x m.b.x : Int) : ℝ) ∧
    ((min m.a.y m.b.y : Int) : ℝ) ≤ y ∧ y ≤ ((max m.a.y m.b.y : Int) : ℝ) ∧
    ((min m.a.z m.b.z : Int) : ℝ) ≤ z ∧ z ≤ ((max m.a.z m.b.z : Int) : ℝ) := by
  rcases h with h | ⟨-, s, h0, h1, rfl, rfl, rfl⟩
  · exact h.2
  · exact ⟨(between _ _ h0 h1).1, (between _ _ h0 h1).2, (between _ _ h0 h1).1,
      (between _ _ h0 h1).2, (between _ _ h0 h1).1, (between _ _ h0 h1).2⟩

/-- The point is in the machine's travel. -/
def Machine.Holds (M : Machine) (x y z : ℝ) : Prop :=
  (M.lo.x : ℝ) ≤ x ∧ x ≤ M.hi.x ∧ (M.lo.y : ℝ) ≤ y ∧ y ≤ M.hi.y ∧ (M.lo.z : ℝ) ≤ z ∧ z ≤ M.hi.z

/-- **The machine allows the move**: the tool tip is in the travel at every point, and a cutting
move has a feed and a spindle speed within the limits (and the spindle never goes faster than the
machine's limit). -/
def Move.Allowed (M : Machine) (m : Move) : Prop :=
  (∀ x y z : ℝ, m.Reach x y z → M.Holds x y z) ∧
  (m.rapid = false → m.feed ≤ M.maxFeed ∧ m.spinning = true ∧ M.minRpm ≤ m.rpm) ∧
  m.rpm ≤ M.maxRpm

/-- The check of the machine is right. -/
theorem allows_sound {M : Machine} {m : Move} (h : M.allows m = true) : m.Allowed M := by
  simp only [Machine.allows, P3.inside, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩⟩, hc⟩, hr⟩ := h
  refine ⟨fun x y z hx => ?_, fun hrapid => ?_, hr⟩
  · obtain ⟨x1, x2, y1, y2, z1, z2⟩ := hx.box
    have e1 : (M.lo.x : ℝ) ≤ ((min m.a.x m.b.x : Int) : ℝ) := by exact_mod_cast le_min a1 b1
    have e2 : ((max m.a.x m.b.x : Int) : ℝ) ≤ M.hi.x := by exact_mod_cast max_le a2 b2
    have e3 : (M.lo.y : ℝ) ≤ ((min m.a.y m.b.y : Int) : ℝ) := by exact_mod_cast le_min a3 b3
    have e4 : ((max m.a.y m.b.y : Int) : ℝ) ≤ M.hi.y := by exact_mod_cast max_le a4 b4
    have e5 : (M.lo.z : ℝ) ≤ ((min m.a.z m.b.z : Int) : ℝ) := by exact_mod_cast le_min a5 b5
    have e6 : ((max m.a.z m.b.z : Int) : ℝ) ≤ M.hi.z := by exact_mod_cast max_le a6 b6
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [hrapid] at hc
    simp only [Bool.false_eq_true, false_or] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-- A point in the cylinder `c` whose axis stands at `(x, y)` with its tip at the height `z`:
less than the radius from the axis, and between the two heights. -/
def Cyl.Contains (c : Cyl) (x y z x' y' z' : ℝ) : Prop :=
  (x - x') ^ 2 + (y - y') ^ 2 < (c.r : ℝ) ^ 2 ∧ z + c.lo ≤ z' ∧ z' ≤ z + c.hi

/-- No place of the tip during the move puts a point of the tree in the cylinder. -/
def Cyl.Misses (c : Cyl) (m : Move) (T : Tree) : Prop :=
  ∀ x y z : ℝ, m.Reach x y z → ∀ x' y' z' : ℝ, T.Holds x' y' z' → ¬ c.Contains x y z x' y' z'

/-- **The cylinder is clear of the scene during the move**: at no place of the tip does it contain
a point of a solid obstacle, nor of the stock; except that the cutting part may be in the stock
while the tool cuts or goes straight up (`Move.rises`). -/
def Cyl.Clear (c : Cyl) (m : Move) (S : Scene) : Prop :=
  c.Misses m S.solid ∧
    ((c.cutting = true ∧ (m.rapid = false ∨ m.rises = true)) ∨ c.Misses m S.stock)

/-- The check of a cylinder and a tree is right. -/
theorem clearTree_sound {c : Cyl} {m : Move} {T : Tree} (hr : 0 ≤ c.r) (hT : T.ok = true)
    (h : m.clearTree c T = true) : c.Misses m T := by
  intro x y z hx x' y' z' ⟨s, hs, hz1, hz2, hi⟩ ⟨hd, hc1, hc2⟩
  obtain ⟨-, -, -, -, hzmin, hzmax⟩ := hx.box
  have z0 : (((min m.a.z m.b.z + c.lo : Int)) : ℝ) ≤ z' := by push_cast at hzmin hzmax ⊢; linarith
  have z1 : z' ≤ (((max m.a.z m.b.z + c.hi : Int)) : ℝ) := by push_cast at hzmin hzmax ⊢; linarith
  have hs' : (c.r : ℝ) ^ 2 ≤ (x - x') ^ 2 + (y - y') ^ 2 := by
    rcases hx with ⟨hrap, hb⟩ | ⟨hrap, sp, h0, h1, hxx, hyy, -⟩
    · simp only [Move.clearTree, hrap, ite_true] at h
      exact Tree.clearBox_sound hr hT h ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩ s hs x' y' z' hi hz1
        hz2 z0 z1
    · simp only [Move.clearTree, hrap, Bool.false_eq_true, ite_false] at h
      exact Tree.clear_sound hr hT h ⟨sp, h0, h1, hxx, hyy⟩ s hs x' y' z' hi hz1 hz2 z0 z1
  linarith

/-- The check of a cylinder and the scene is right. -/
theorem clearOf_sound {c : Cyl} {m : Move} {S : Scene} (hr : 0 ≤ c.r) (hS : S.solid.ok = true)
    (hs : S.stock.ok = true) (h : c.clearOf m S = true) : c.Clear m S := by
  unfold Cyl.clearOf at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨clearTree_sound hr hS h.1, ?_⟩
  rcases h.2 with h2 | h2
  · left
    refine ⟨h2.1, ?_⟩
    rcases h2.2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3
  · exact Or.inr (clearTree_sound hr hs h2)

/-- The tool of the move is in the list, and every cylinder of it is clear of the scene. -/
theorem moveClear_sound {tools : List Tool} {S : Scene} {m : Move}
    (hr : ∀ t ∈ tools, ∀ c ∈ t.cyls, 0 ≤ c.r) (hS : S.solid.ok = true) (hs : S.stock.ok = true)
    (h : moveClear tools S m = true) :
    ∃ t ∈ tools, t.number = m.tool ∧ ∀ c ∈ t.cyls, c.Clear m S := by
  unfold moveClear at h
  split at h
  · exact absurd h (by simp)
  · rename_i t hf
    refine ⟨t, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
    simp only [List.all_eq_true] at h
    exact fun c hc => clearOf_sound (hr t (List.mem_of_find?_eq_some hf) c hc) hS hs (h c hc)

/-- **Every move of the program is allowed and clear.** If `checkMoves` says yes (and the tools
have no negative radius and the trees are in order), then every move is allowed by the machine,
its tool is in the list, and no cylinder of that tool contains a point of the scene at any place
of the tip. -/
theorem checkMoves_sound {M : Machine} {tools : List Tool} {S : Scene} {moves : Array Move}
    (hr : ∀ t ∈ tools, ∀ c ∈ t.cyls, 0 ≤ c.r) (hS : S.solid.ok = true) (hs : S.stock.ok = true)
    (h : checkMoves M tools S moves = true) :
    ∀ m ∈ moves, m.Allowed M ∧ ∃ t ∈ tools, t.number = m.tool ∧ ∀ c ∈ t.cyls, c.Clear m S := by
  intro m hm
  unfold checkMoves at h
  rw [Array.all_eq_true_iff_forall_mem] at h
  have hm' := h m hm
  simp only [Bool.and_eq_true] at hm'
  exact ⟨allows_sound hm'.1, moveClear_sound hr hS hs hm'.2⟩

end Englib.Manufacturing.Cnc
