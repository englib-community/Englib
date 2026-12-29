/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Print.Defs
public import Englib.Manufacturing.Cnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A 3D printing program stays within the printer and its limits

The moves of a program (`Englib.Manufacturing.Print.Defs`, `parse`) are checked against a printer.
This file says what it means, for every point of every move, and proves that what the checker
computes implies it.

## Main definitions

* `PMove.Reach`: where the nozzle may be during a move: on the straight line from its start to its
  end.
* `PMove.Allowed`: the claim for one move.

## Main statements

* `checkPrint_sound`: if `checkPrint` says yes, every move is allowed, and every temperature that
  the program asks is within the limits.

## What this does not say

The program is what `parse` says it is; that a real firmware reads it the same way is an
assumption. Nothing is said about the part that is printed, about the nozzle against the material
already printed, or about the quality.

## Summary

- Contents: the moves of a printing program against the build volume and the limits of a printer
- Results: **at every point of every move the nozzle is in the build volume; every move is within
  the limits of speed and flow; the nozzle is hot when it extrudes; the temperatures are within
  the limits**

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Print

open Englib.Manufacturing.Cnc (P3 Cyl OnSeg between_in legClear_sound)
open Englib.Core.Clearance (Prism InTri Tree)

/-- Where the nozzle may be during the move `m`, in micrometres: on the straight line. -/
def PMove.Reach (m : PMove) (x y z : ℝ) : Prop := OnSeg m.a m.b x y z

/-- The point is in the build volume. -/
def PMachine.Holds (M : PMachine) (x y z : ℝ) : Prop :=
  (M.lo.x : ℝ) ≤ x ∧ x ≤ M.hi.x ∧ (M.lo.y : ℝ) ≤ y ∧ y ≤ M.hi.y ∧ (M.lo.z : ℝ) ≤ z ∧ z ≤ M.hi.z

/-- **The printer allows the move**: the nozzle is in the build volume at every place it may have;
the feed is within the limit; a move of the filament comes after the wait for a temperature at
which the firmware lets it move; the flow of plastic out of the nozzle is within the limit
(`dNet · feed` at most `F` times the length, squared, or a filament alone at a feed of at most
`F / 1000`); the filament pulled back is never more than the limit. -/
def PMove.Allowed (M : PMachine) (m : PMove) : Prop :=
  (∀ x y z : ℝ, m.Reach x y z → M.Holds x y z) ∧ 0 ≤ m.feed ∧ m.feed ≤ M.maxFeed ∧
  (m.dE ≠ 0 → M.minExtrude ≤ m.hot) ∧
  (0 < m.dNet →
    (m.len2 = 0 → m.feed * 1000 ≤ M.flowF) ∧
    (m.len2 ≠ 0 → (m.dNet * m.feed) * (m.dNet * m.feed) ≤ M.flowF * M.flowF * m.len2)) ∧
  m.ret ≤ M.maxRetract

/-- A segment between two points of the build volume lies in it. -/
lemma PMachine.Holds.of_seg {M : PMachine} {p q : P3} (hp : M.inside p = true)
    (hq : M.inside q = true) {x y z : ℝ} (h : OnSeg p q x y z) : M.Holds x y z := by
  simp only [PMachine.inside, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := hp
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩ := hq
  obtain ⟨s, h0, h1, rfl, rfl, rfl⟩ := h
  exact ⟨(between_in h0 h1 ⟨p1, p2⟩ ⟨q1, q2⟩).1, (between_in h0 h1 ⟨p1, p2⟩ ⟨q1, q2⟩).2,
    (between_in h0 h1 ⟨p3, p4⟩ ⟨q3, q4⟩).1, (between_in h0 h1 ⟨p3, p4⟩ ⟨q3, q4⟩).2,
    (between_in h0 h1 ⟨p5, p6⟩ ⟨q5, q6⟩).1, (between_in h0 h1 ⟨p5, p6⟩ ⟨q5, q6⟩).2⟩

/-- The check of one move is right. -/
theorem allows_sound {M : PMachine} {m : PMove} (h : M.allows m = true) : m.Allowed M := by
  simp only [PMachine.allows, PMachine.flowOk, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hf⟩, hflow⟩, hhot⟩, hret⟩ := h
  refine ⟨fun x y z hx => PMachine.Holds.of_seg ha hb hx, hf.1, hf.2, fun hne => ?_,
    fun hpos => ?_, hret⟩
  · rcases hhot with h | h
    · exact absurd (beq_iff_eq.1 h) hne
    · exact h
  · have hnot : ¬ m.dNet ≤ 0 := not_le.2 hpos
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have := hflow.resolve_left hnot
      simpa [h0] using this
    · have := hflow.resolve_left hnot
      have h1 : ¬ m.len2 = 0 := h0
      simpa [h1] using this

/-- The square of the length of a move is not negative. -/
lemma PMove.len2_nonneg (m : PMove) : 0 ≤ m.len2 := by
  unfold PMove.len2
  nlinarith [mul_self_nonneg (m.b.x - m.a.x), mul_self_nonneg (m.b.y - m.a.y),
    mul_self_nonneg (m.b.z - m.a.z)]

/-- From the whole-number limit to the flow, with a section `A` of the filament, at most the
rounded section `Ahi`, and `F · Ahi ≤ q'`: the square of `dE · A · feed` is at most `q'² ℓ²`. -/
lemma flow_sq {dE feed len2 F : Int} {A Ahi q' : ℝ} (hA0 : 0 ≤ A) (hAA : A ≤ Ahi)
    (hF0 : 0 ≤ F) (hFA : (F : ℝ) * Ahi ≤ q') (hlen : 0 ≤ len2)
    (h : (dE * feed) * (dE * feed) ≤ F * F * len2) :
    ((dE : ℝ) * A * feed) ^ 2 ≤ q' ^ 2 * len2 := by
  have h' : ((dE : ℝ) * feed) * ((dE : ℝ) * feed) ≤ (F : ℝ) * F * len2 := by exact_mod_cast h
  have hF : (0 : ℝ) ≤ F := by exact_mod_cast hF0
  have hl : (0 : ℝ) ≤ len2 := by exact_mod_cast hlen
  have h1 : (A * F) ^ 2 ≤ q' ^ 2 := by
    have : A * F ≤ q' := by nlinarith [mul_le_mul_of_nonneg_right hAA hF]
    exact pow_le_pow_left₀ (mul_nonneg hA0 hF) this 2
  calc ((dE : ℝ) * A * feed) ^ 2 = A ^ 2 * (((dE : ℝ) * feed) * ((dE : ℝ) * feed)) := by ring
    _ ≤ A ^ 2 * ((F : ℝ) * F * len2) := mul_le_mul_of_nonneg_left h' (sq_nonneg A)
    _ = (A * F) ^ 2 * len2 := by ring
    _ ≤ q' ^ 2 * len2 := mul_le_mul_of_nonneg_right h1 hl

/-- The filament alone, at a feed `feed` with `feed · 1000 ≤ F`: its flow is within the limit. -/
lemma flow_alone {feed F : Int} {A Ahi q' : ℝ} (hAA : A ≤ Ahi) (hf : 0 ≤ feed)
    (hFA : (F : ℝ) * Ahi ≤ q') (hAhi : 0 ≤ Ahi) (h : feed * 1000 ≤ F) :
    A * feed ≤ q' / 1000 := by
  have hf' : (0 : ℝ) ≤ feed := by exact_mod_cast hf
  have h' : (feed : ℝ) * 1000 ≤ F := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right hAA hf', mul_le_mul_of_nonneg_left h' hAhi]

/-- **Every move of the program is allowed, and every temperature is within the limits.** -/
theorem checkPrint_sound {M : PMachine} {moves : Array PMove} {heats : Array Heat}
    (h : checkPrint M moves heats = true) :
    (∀ m ∈ moves, m.Allowed M) ∧
      ∀ t ∈ heats, 0 ≤ t.value ∧ t.value ≤ (if t.bed then M.maxBed else M.maxHotend) := by
  unfold checkPrint at h
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  refine ⟨fun m hm => allows_sound (h.1 m hm), fun t ht => ?_⟩
  have := h.2 t ht
  simp only [PMachine.heatOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- The material printed before the moment `now`: a point of the box of a bead (see
`PMove.beadPrisms`) of a move that came before (`born < now`). -/
def Material (ps : List Prism) (now : Nat) (x y z : ℝ) : Prop :=
  ∃ s ∈ ps, s.born < now ∧ (s.lo : ℝ) ≤ z ∧ z ≤ s.hi ∧ InTri s.t x y

/-- **The head is clear of the material printed before the move `j`**: no cylinder of the head,
lowered by the lift if the move goes sideways without extruding, contains a point of that
material, at any place of the nozzle along the move. -/
def PMove.HeadClear (hd : Head) (ps : List Prism) (j : Nat) (m : PMove) : Prop :=
  ∀ c ∈ hd.cyls, ∀ x y z : ℝ, OnSeg m.a m.b x y z → ∀ x' y' z' : ℝ, Material ps j x' y' z' →
    ¬ (c.lowered (if m.lifts then hd.lift else 0)).Contains x y z x' y' z'

/-- **Every bead fits, and the head is clear of the material of every earlier move.** If
`checkPart` says yes (and no cylinder has a negative radius), then for each move, the plastic that
it pushes out fits in a bead of the stated width and height along its path (the square of
`dNet · area` is at most the square of `1000 · w · h` times the squared length), and the head is
clear of the beads of the moves before it. -/
theorem checkPart_sound {bd : Bead} {hd : Head} {moves : Array PMove}
    (hr : ∀ c ∈ hd.cyls, 0 ≤ c.r) (h : checkPart bd hd moves = true) :
    (∀ m ∈ moves, m.extrudes = true →
      (m.dNet * bd.area) * (m.dNet * bd.area) ≤
        (1000 * bd.w * bd.h) * (1000 * bd.w * bd.h) * m.len2) ∧
    ∀ j (hj : j < moves.size), (moves[j]).HeadClear hd (beadPrisms bd moves) j := by
  unfold checkPart at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨hf, hok⟩, hps⟩, hh⟩ := h
  refine ⟨fun m hm he => ?_, fun j hj => ?_⟩
  · have := hf m hm
    simpa [Bead.fits, he] using this
  · intro c hc x y z hs x' y' z' hmat hcont
    have hj' := hh j hj
    simp only [headClear, List.all_eq_true] at hj'
    have hget : moves[j]! = moves[j] := by simp [hj]
    rw [hget] at hj'
    obtain ⟨s, hsm, hn, hlo, hhi, hi⟩ := hmat
    exact legClear_sound (c := c.lowered (if (moves[j]).lifts then hd.lift else 0))
      (T := Tree.ofList (beadPrisms bd moves).length (beadPrisms bd moves)) (now := j)
      (by simpa [Cyl.lowered] using hr c hc) hok (hj' c hc) hs x' y' z'
      ⟨s, by rw [hps]; exact hsm, hn, hlo, hhi, hi⟩ hcont

end Englib.Manufacturing.Print
