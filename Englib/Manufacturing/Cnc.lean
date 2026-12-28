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
  move, on the pieces of its path for a rapid move of a machine whose way of moving is stated,
  anywhere in the box of the two ends for a rapid move of unknown behaviour.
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

/-- `(x, y, z)` is a point of the segment from `a` to `b`. -/
def OnSeg (a b : P3) (x y z : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = a.x + s * (b.x - a.x) ∧ y = a.y + s * (b.y - a.y) ∧
    z = a.z + s * (b.z - a.z)

/-- Where the tip of the tool may be during the move `m`, in micrometres, on a machine that moves
in rapid moves as `mode` says: on the pieces of the path (`Move.legs`: the straight line for a
cutting move) and, for a rapid move of unknown behaviour, anywhere in the box of the two ends. -/
def Move.Reach (m : Move) (mode : RapidMode) (x y z : ℝ) : Prop :=
  (m.legs mode = none ∧
    ((min m.a.x m.b.x : Int) : ℝ) ≤ x ∧ x ≤ ((max m.a.x m.b.x : Int) : ℝ) ∧
    ((min m.a.y m.b.y : Int) : ℝ) ≤ y ∧ y ≤ ((max m.a.y m.b.y : Int) : ℝ) ∧
    ((min m.a.z m.b.z : Int) : ℝ) ≤ z ∧ z ≤ ((max m.a.z m.b.z : Int) : ℝ)) ∨
  ∃ ls, m.legs mode = some ls ∧ ∃ l ∈ ls, OnSeg l.1 l.2 x y z

/-- A coordinate on the line from `a` to `c` lies between them. -/
lemma between (a c : Int) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((min a c : Int) : ℝ) ≤ a + s * (c - a) ∧ (a + s * (c - a) : ℝ) ≤ ((max a c : Int) : ℝ) := by
  have h1' : ((min a c : Int) : ℝ) ≤ a := by exact_mod_cast min_le_left a c
  have h2' : ((min a c : Int) : ℝ) ≤ c := by exact_mod_cast min_le_right a c
  have h3' : (a : ℝ) ≤ ((max a c : Int) : ℝ) := by exact_mod_cast le_max_left a c
  have h4' : (c : ℝ) ≤ ((max a c : Int) : ℝ) := by exact_mod_cast le_max_right a c
  constructor <;> nlinarith

/-- A coordinate on the line from `a` to `c`, both in `lo .. hi`, is in `lo .. hi`. -/
lemma between_in {lo hi a c : Int} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : lo ≤ a ∧ a ≤ hi)
    (hc : lo ≤ c ∧ c ≤ hi) : (lo : ℝ) ≤ a + s * (c - a) ∧ (a + s * (c - a) : ℝ) ≤ hi := by
  have h1' : (lo : ℝ) ≤ a := by exact_mod_cast ha.1
  have h2' : (lo : ℝ) ≤ c := by exact_mod_cast hc.1
  have h3' : (a : ℝ) ≤ hi := by exact_mod_cast ha.2
  have h4' : (c : ℝ) ≤ hi := by exact_mod_cast hc.2
  constructor <;> nlinarith

/-- The point is in the machine's travel. -/
def Machine.Holds (M : Machine) (x y z : ℝ) : Prop :=
  (M.lo.x : ℝ) ≤ x ∧ x ≤ M.hi.x ∧ (M.lo.y : ℝ) ≤ y ∧ y ≤ M.hi.y ∧ (M.lo.z : ℝ) ≤ z ∧ z ≤ M.hi.z

/-- A segment between two points of the travel lies in the travel. -/
lemma Machine.Holds.of_seg {M : Machine} {p q : P3} (hp : p.inside M = true)
    (hq : q.inside M = true) {x y z : ℝ} (h : OnSeg p q x y z) : M.Holds x y z := by
  simp only [P3.inside, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := hp
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩ := hq
  obtain ⟨s, h0, h1, rfl, rfl, rfl⟩ := h
  exact ⟨(between_in h0 h1 ⟨p1, p2⟩ ⟨q1, q2⟩).1, (between_in h0 h1 ⟨p1, p2⟩ ⟨q1, q2⟩).2,
    (between_in h0 h1 ⟨p3, p4⟩ ⟨q3, q4⟩).1, (between_in h0 h1 ⟨p3, p4⟩ ⟨q3, q4⟩).2,
    (between_in h0 h1 ⟨p5, p6⟩ ⟨q5, q6⟩).1, (between_in h0 h1 ⟨p5, p6⟩ ⟨q5, q6⟩).2⟩

/-- **The machine allows the move**: the tool tip is in the travel at every place it may have, and
a cutting move has a feed and a spindle speed within the limits (and the spindle never goes faster
than the machine's limit). -/
def Move.Allowed (M : Machine) (m : Move) : Prop :=
  (∀ x y z : ℝ, m.Reach M.rapid x y z → M.Holds x y z) ∧
  (m.rapid = false → m.feed ≤ M.maxFeed ∧ m.spinning = true ∧ M.minRpm ≤ m.rpm) ∧
  m.rpm ≤ M.maxRpm

/-- The check of the machine is right. -/
theorem allows_sound {M : Machine} {m : Move} (h : M.allows m = true) : m.Allowed M := by
  simp only [Machine.allows, P3.inside, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩⟩, hl⟩, hc⟩, hr⟩ := h
  refine ⟨fun x y z hx => ?_, fun hrapid => ?_, hr⟩
  · rcases hx with ⟨-, x1, x2, y1, y2, z1, z2⟩ | ⟨ls, hls, l, hlm, hs⟩
    · have e1 : (M.lo.x : ℝ) ≤ ((min m.a.x m.b.x : Int) : ℝ) := by exact_mod_cast le_min a1 b1
      have e2 : ((max m.a.x m.b.x : Int) : ℝ) ≤ M.hi.x := by exact_mod_cast max_le a2 b2
      have e3 : (M.lo.y : ℝ) ≤ ((min m.a.y m.b.y : Int) : ℝ) := by exact_mod_cast le_min a3 b3
      have e4 : ((max m.a.y m.b.y : Int) : ℝ) ≤ M.hi.y := by exact_mod_cast max_le a4 b4
      have e5 : (M.lo.z : ℝ) ≤ ((min m.a.z m.b.z : Int) : ℝ) := by exact_mod_cast le_min a5 b5
      have e6 : ((max m.a.z m.b.z : Int) : ℝ) ≤ M.hi.z := by exact_mod_cast max_le a6 b6
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [Machine.legsInside, hls, List.all_eq_true, Bool.and_eq_true] at hl
      exact Machine.Holds.of_seg (hl l hlm).1 (hl l hlm).2 hs
  · rw [hrapid] at hc
    simp only [Bool.false_eq_true, false_or] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-- A point of a tree of prisms is `T.Holds`; a point in the cylinder `c` whose axis stands at
`(x, y)` with its tip at the height `z`: less than the radius from the axis, and between the two
heights. -/
def Cyl.Contains (c : Cyl) (x y z x' y' z' : ℝ) : Prop :=
  (x - x') ^ 2 + (y - y') ^ 2 < (c.r : ℝ) ^ 2 ∧ z + c.lo ≤ z' ∧ z' ≤ z + c.hi

/-- A place of the tip where the cutting part may be in the stock: the tool cuts, or goes straight
up, or goes down into the hole that it just cut. -/
def Move.Free (m : Move) (mode : RapidMode) (x y z : ℝ) : Prop :=
  m.rapid = false ∨ m.inCut = true ∨ m.rises = true ∨
    ∃ ls, m.legs mode = some ls ∧ ∃ l ∈ ls, l.1.risesTo l.2 = true ∧ OnSeg l.1 l.2 x y z

/-- No place of the tip during the move puts a point of the tree in the cylinder; for the stock,
the places where the cutting part is free to be in it are left out. -/
def Cyl.Misses (c : Cyl) (mode : RapidMode) (m : Move) (T : Tree) (stock : Bool) : Prop :=
  ∀ x y z : ℝ, m.Reach mode x y z → ¬ (stock = true ∧ c.cutting = true ∧ m.Free mode x y z) →
    ∀ x' y' z' : ℝ, T.Holds x' y' z' → ¬ c.Contains x y z x' y' z'

/-- **The cylinder is clear of the scene during the move**: at no place of the tip does it contain
a point of a solid obstacle, nor of the stock (except the cutting part where it is free to be in
the stock: `Move.Free`). -/
def Cyl.Clear (mode : RapidMode) (c : Cyl) (m : Move) (S : Scene) : Prop :=
  c.Misses mode m S.solid false ∧ c.Misses mode m S.stock true

/-- One straight piece of a path against a tree is right. -/
theorem legClear_sound {c : Cyl} {T : Tree} {a b : P3} (hr : 0 ≤ c.r) (hT : T.ok = true)
    (h : c.legClear T a b = true) {x y z : ℝ} (hs : OnSeg a b x y z) :
    ∀ x' y' z' : ℝ, T.Holds x' y' z' → ¬ c.Contains x y z x' y' z' := by
  intro x' y' z' ⟨s, hs', hz1, hz2, hi⟩ ⟨hd, hc1, hc2⟩
  obtain ⟨sp, h0, h1, hx, hy, hz⟩ := hs
  have hb := between a.z b.z h0 h1
  rw [← hz] at hb
  have z0 : (((min a.z b.z + c.lo : Int)) : ℝ) ≤ z' := by push_cast at hb ⊢; linarith
  have z1 : z' ≤ (((max a.z b.z + c.hi : Int)) : ℝ) := by push_cast at hb ⊢; linarith
  have hs'' : (c.r : ℝ) ^ 2 ≤ (x - x') ^ 2 + (y - y') ^ 2 :=
    Tree.clear_sound hr hT h ⟨sp, h0, h1, hx, hy⟩ s hs' x' y' z' hi hz1 hz2 z0 z1
  linarith

/-- The check of a cylinder and a tree is right. -/
theorem clearTree_sound {c : Cyl} {mode : RapidMode} {m : Move} {T : Tree} {stock : Bool}
    (hr : 0 ≤ c.r) (hT : T.ok = true) (h : m.clearTree mode c T stock = true) :
    c.Misses mode m T stock := by
  intro x y z hx hfree
  unfold Move.clearTree at h
  rcases hx with ⟨hnone, x1, x2, y1, y2, z1, z2⟩ | ⟨ls, hls, l, hl, hs⟩
  · simp only [hnone, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact absurd ⟨h.1.1, h.1.2, by
        rcases h.2 with h2 | h2
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inl h2)⟩ hfree
    · intro x' y' z' ⟨s, hs', hz1, hz2, hi⟩ ⟨hd, hc1, hc2⟩
      have z0 : (((min m.a.z m.b.z + c.lo : Int)) : ℝ) ≤ z' := by
        push_cast at z1 ⊢; linarith
      have z1' : z' ≤ (((max m.a.z m.b.z + c.hi : Int)) : ℝ) := by
        push_cast at z2 ⊢; linarith
      have hs'' : (c.r : ℝ) ^ 2 ≤ (x - x') ^ 2 + (y - y') ^ 2 :=
        Tree.clearBox_sound hr hT h ⟨x1, x2, y1, y2⟩ s hs' x' y' z' hi hz1 hz2 z0 z1'
      linarith
  · simp only [hls, List.all_eq_true] at h
    have hl' := h l hl
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hl'
    rcases hl' with ⟨⟨hst, hcu⟩, hex⟩ | hcl
    · refine absurd ⟨hst, hcu, ?_⟩ hfree
      rcases hex with (hex | hex) | hex
      · exact Or.inl hex
      · exact Or.inr (Or.inl hex)
      · exact Or.inr (Or.inr (Or.inr ⟨ls, hls, l, hl, hex, hs⟩))
    · exact legClear_sound hr hT hcl hs

/-- The check of a cylinder and the scene is right. -/
theorem clearOf_sound {mode : RapidMode} {c : Cyl} {m : Move} {S : Scene} (hr : 0 ≤ c.r)
    (hS : S.solid.ok = true) (hs : S.stock.ok = true) (h : c.clearOf mode m S = true) :
    c.Clear mode m S := by
  unfold Cyl.clearOf at h
  simp only [Bool.and_eq_true] at h
  exact ⟨clearTree_sound hr hS h.1, clearTree_sound hr hs h.2⟩

/-- The tool of the move is in the list, and every cylinder of it is clear of the scene. -/
theorem moveClear_sound {mode : RapidMode} {tools : List Tool} {S : Scene} {m : Move}
    (hr : ∀ t ∈ tools, ∀ c ∈ t.cyls, 0 ≤ c.r) (hS : S.solid.ok = true) (hs : S.stock.ok = true)
    (h : moveClear mode tools S m = true) :
    ∃ t ∈ tools, t.number = m.tool ∧ ∀ c ∈ t.cyls, c.Clear mode m S := by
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
of the tip (on the machine's way of making rapid moves). -/
theorem checkMoves_sound {M : Machine} {tools : List Tool} {S : Scene} {moves : Array Move}
    (hr : ∀ t ∈ tools, ∀ c ∈ t.cyls, 0 ≤ c.r) (hS : S.solid.ok = true) (hs : S.stock.ok = true)
    (h : checkMoves M tools S moves = true) :
    ∀ m ∈ moves, m.Allowed M ∧
      ∃ t ∈ tools, t.number = m.tool ∧ ∀ c ∈ t.cyls, c.Clear M.rapid m S := by
  intro m hm
  unfold checkMoves at h
  rw [Array.all_eq_true_iff_forall_mem] at h
  have hm' := h m hm
  simp only [Bool.and_eq_true] at hm'
  exact ⟨allows_sound hm'.1, moveClear_sound hr hS hs hm'.2⟩

end Englib.Manufacturing.Cnc
