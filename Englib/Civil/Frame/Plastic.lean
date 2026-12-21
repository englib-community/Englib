/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Frame.Equilibrium
public import Englib.Civil.Frame.Plastic.Defs
public import Mathlib.Analysis.Convex.Combination

/-!
# Plane frames: virtual work and the static theorem of plasticity

A collapse mechanism of a plane frame moves its nodes: velocities `u` (horizontal), `w`
(vertical) and `θ` (anticlockwise rotation) at every node. Each member moves as a rigid body
except for a rate of stretching along its axis and for hinge rotations at its two ends,
relative to its chord. A rigid, perfectly plastic frame collapses under its loads if some
mechanism takes more work from the loads than its members can dissipate.

## Main definitions

* `Frame.Motion`: velocities of the nodes.
* `Frame.elong`, `Frame.chord`, `Frame.hingeS`, `Frame.hingeE`: the stretching rate of a member,
  the rotation rate of its chord, and the hinge rotation rates at its start and its end.
* `Frame.loadWork`, `Frame.memberWork`: work rates of the nodal loads and reactions, and of the
  forces inside a member.
* `Frame.dissipation`: the largest work rate a member can take when its axial force `N` and its
  end moments `M` satisfy `|N| / axial + |M| / bending ≤ 1` at both ends.

## Main statements

* `Frame.virtual_work`: **for any motion, the loads and reactions do the work that the member
  forces do** (principle of virtual work), for every state in equilibrium.
* `Frame.work_le_dissipation`: a member within the linear interaction takes at most its
  `dissipation`.
* `Frame.mem_of_diamond`: a convex yield set that contains the points `(±axial, 0)` and
  `(0, ±bending)` contains every point of the linear interaction `|N| / axial + |M| / bending ≤ 1`.
* `Frame.static`: **static theorem**: if a state in equilibrium passes the strength check
  (`StrengthOK`), no motion takes more work from the loads and reactions than the members
  dissipate.
* `Frame.dissipation_le_dissUpQ`: the checker's rational bound of the dissipation.
* `Frame.static_without`: **the static theorem for a damaged frame**: members carrying no force
  (removed) dissipate nothing, and the others suffice.
* `Frame.static_of_yield`: the same for any convex yield sets of the sections that contain
  those four points, and any bound `D` of the work each member can take.

## Implementation notes

Rigid, perfectly plastic members, small displacements, loads at nodes. A member deforms only
at its ends (hinges) and along its axis; shear does no work. To let a hinge form inside a
member, put a node there: since the check holds everywhere in every member
(`Frame.strength`), the state extends to the split member. The yield set of a section links
its axial force and its bending moment; any convex one through `(±axial, 0)` and
`(0, ±bending)` contains the linear interaction, so `static_of_yield` holds with the real
section's yield set and the strengths of the certificate. Buckling, fracture, loss of
ductility and second-order effects are not covered. The static (lower bound) theorem is due to
Gvozdev (1936) and to Drucker, Greenberg and Prager (1952).

## Tags

frame, virtual work, static theorem, plastic collapse, plastic hinge, interaction

## Summary

- Contents: virtual work and plastic collapse of plane frames
- Results: **principle of virtual work**; **static theorem**: a state within the linear
  interaction rules out collapse, for any convex section yield set through the same strengths

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

open Finset

namespace Englib

namespace Frame

variable {n m : ℕ} (F : Frame n m)

/-- Velocities of the nodes: horizontal, vertical, and anticlockwise rotation (real numbers). -/
structure Motion (n : ℕ) where
  /-- Horizontal velocity. -/
  u : Fin n → ℝ
  /-- Vertical velocity. -/
  w : Fin n → ℝ
  /-- Anticlockwise rotation rate. -/
  θ : Fin n → ℝ

variable (v : Motion n)

/-- Stretching of member `j` times its length: `(Δu, Δw) · (dx, dy)`, with `Δ` from its start
to its end. -/
def stretch (j : Fin m) : ℝ :=
  (v.u (F.stop j) - v.u (F.start j)) * F.dx j + (v.w (F.stop j) - v.w (F.start j)) * F.dy j

/-- Rate of stretching of member `j` (lengthening positive). -/
noncomputable def elong (j : Fin m) : ℝ := F.stretch v j / √(F.lenSq j : ℝ)

/-- Rotation rate of the chord of member `j` (anticlockwise). -/
noncomputable def chord (j : Fin m) : ℝ :=
  ((v.w (F.stop j) - v.w (F.start j)) * F.dx j - (v.u (F.stop j) - v.u (F.start j)) * F.dy j) /
    F.lenSq j

/-- Rotation rate of the hinge at the start of member `j`, relative to its chord. -/
noncomputable def hingeS (j : Fin m) : ℝ := v.θ (F.start j) - F.chord v j

/-- Rotation rate of the hinge at the end of member `j`, relative to its chord. -/
noncomputable def hingeE (j : Fin m) : ℝ := v.θ (F.stop j) - F.chord v j

/-- Work rate of the loads and reactions (`px`, `py`, `pm` of the state). -/
def loadWork (s : State n m) : ℝ :=
  ∑ i, ((s.px i : ℝ) * v.u i + (s.py i : ℝ) * v.w i + (s.pm i : ℝ) * v.θ i)

/-- Work rate of the forces inside member `j`: the tension `-axial` on the stretching, and the
end moments on the hinge rotations. -/
noncomputable def memberWork (s : State n m) (j : Fin m) : ℝ :=
  -F.axial s j * F.elong v j + (s.ms j : ℝ) * F.hingeS v j + (s.me j : ℝ) * F.hingeE v j

/-- The largest work rate member `j` can take within the linear interaction with strengths
`c.axial` and `c.bending`: `max (axial |elong|) (bending (|hingeS| + |hingeE|))`. -/
noncomputable def dissipation (c : Capacity m) (j : Fin m) : ℝ :=
  max ((c.axial j : ℝ) * |F.elong v j|)
    ((c.bending j : ℝ) * (|F.hingeS v j| + |F.hingeE v j|))

/-- What the members take at the nodes, weighted by real numbers. -/
theorem sum_mul_taken_real (c : Fin n → ℝ) (a b : Fin m → ℚ) :
    ∑ i, c i * (F.taken a b i : ℝ) =
      ∑ j, (c (F.start j) * (a j : ℝ) + c (F.stop j) * (b j : ℝ)) := by
  simp only [taken, Rat.cast_sum, Rat.cast_add, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_add, sum_add_distrib, apply_ite (fun q : ℚ => (q : ℝ))]

/-- The work of one member, from its end forces. -/
theorem memberWork_eq {s : State n m} (h : F.Equilibrium s) {j : Fin m} (hl : 0 < F.lenSq j) :
    F.memberWork v s j =
      (s.fx j : ℝ) * (v.u (F.start j) - v.u (F.stop j)) +
        (s.fy j : ℝ) * (v.w (F.start j) - v.w (F.stop j)) +
        (s.ms j : ℝ) * v.θ (F.start j) + (s.me j : ℝ) * v.θ (F.stop j) := by
  have hl' : (0 : ℝ) < F.lenSq j := by exact_mod_cast hl
  have hr : √(F.lenSq j : ℝ) * √(F.lenSq j : ℝ) = F.lenSq j := Real.mul_self_sqrt hl'.le
  have hs : √(F.lenSq j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl').ne'
  have hm : (s.ms j : ℝ) + s.me j = (F.dx j : ℝ) * s.fy j - (F.dy j : ℝ) * s.fx j := by
    exact_mod_cast h.member j
  have hL : (F.lenSq j : ℝ) = (F.dx j : ℝ) ^ 2 + (F.dy j : ℝ) ^ 2 := by
    simp only [lenSq]; push_cast; ring
  simp only [memberWork, axial, elong, stretch, hingeS, hingeE, chord]
  rw [neg_mul, div_mul_div_comm, hr]
  push_cast
  field_simp
  rw [hL] at hl' ⊢
  linear_combination (-(v.w (F.stop j) - v.w (F.start j)) * (F.dx j : ℝ) +
    (v.u (F.stop j) - v.u (F.start j)) * (F.dy j : ℝ)) * hm

/-- **Principle of virtual work**: for a state in equilibrium and any motion of the nodes, the
loads and reactions do the work that the member forces do. -/
theorem virtual_work {s : State n m} (h : F.Equilibrium s) (hl : ∀ j, 0 < F.lenSq j) :
    loadWork v s = ∑ j, F.memberWork v s j := by
  have hx := F.sum_mul_taken_real v.u s.fx (fun j => -s.fx j)
  have hy := F.sum_mul_taken_real v.w s.fy (fun j => -s.fy j)
  have hm := F.sum_mul_taken_real v.θ s.ms s.me
  simp only [h.nodeX, h.nodeY, h.nodeM] at hx hy hm
  have e : loadWork v s = ∑ i, v.u i * (s.px i : ℝ) + ∑ i, v.w i * (s.py i : ℝ) +
      ∑ i, v.θ i * (s.pm i : ℝ) := by
    simp only [loadWork, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, hx, hy, hm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [F.memberWork_eq v h (hl j)]
  push_cast
  ring

/-- **A member within the linear interaction takes at most its dissipation**: if
`|N| / P + |a| / M ≤ 1` and `|N| / P + |b| / M ≤ 1`, then
`N e + a x + b y ≤ max (P |e|) (M (|x| + |y|))`. -/
theorem work_le_diamond {P M N a b e x y : ℝ} (hP : 0 < P) (hM : 0 < M)
    (ha : |N| / P + |a| / M ≤ 1) (hb : |N| / P + |b| / M ≤ 1) :
    N * e + a * x + b * y ≤ max (P * |e|) (M * (|x| + |y|)) := by
  set t := |N| / P with ht
  have hN : |N| = t * P := by rw [ht, div_mul_cancel₀ _ hP.ne']
  have ha' : |a| ≤ (1 - t) * M := by
    have := (le_sub_iff_add_le'.2 ha); rwa [div_le_iff₀ hM] at this
  have hb' : |b| ≤ (1 - t) * M := by
    have := (le_sub_iff_add_le'.2 hb); rwa [div_le_iff₀ hM] at this
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hP.le
  have ht1 : 1 - t ≥ 0 := by
    have := abs_nonneg a; have := mul_nonneg (abs_nonneg a) hM.le; nlinarith
  have k1 : N * e ≤ t * (P * |e|) := by
    calc N * e ≤ |N * e| := le_abs_self _
      _ = t * (P * |e|) := by rw [abs_mul, hN]; ring
  have k2 : a * x ≤ (1 - t) * M * |x| := by
    calc a * x ≤ |a * x| := le_abs_self _
      _ = |a| * |x| := abs_mul _ _
      _ ≤ (1 - t) * M * |x| := mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
  have k3 : b * y ≤ (1 - t) * M * |y| := by
    calc b * y ≤ |b * y| := le_abs_self _
      _ = |b| * |y| := abs_mul _ _
      _ ≤ (1 - t) * M * |y| := mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  have k4 : t * (P * |e|) + (1 - t) * (M * (|x| + |y|)) ≤
      max (P * |e|) (M * (|x| + |y|)) := by
    have l1 := mul_le_mul_of_nonneg_left (le_max_left (P * |e|) (M * (|x| + |y|))) ht0
    have l2 := mul_le_mul_of_nonneg_left (le_max_right (P * |e|) (M * (|x| + |y|))) ht1
    linarith
  nlinarith

/-- The strength check bounds both ends of a member: `|N| / axial + |M| / bending ≤ 1` with
`M` the moment at its start or at its end. -/
theorem ends_le {s : State n m} {c : Capacity m} (h : F.Equilibrium s) (hc : F.StrengthOK s c)
    (j : Fin m) :
    |F.axial s j| / c.axial j + |(s.ms j : ℝ)| / c.bending j ≤ 1 ∧
      |F.axial s j| / c.axial j + |(s.me j : ℝ)| / c.bending j ≤ 1 := by
  have h0 := (F.strength h hc j le_rfl zero_le_one).1
  have h1 := (F.strength h hc j zero_le_one le_rfl).1
  have hm : (s.ms j : ℝ) + s.me j = (F.dx j : ℝ) * s.fy j - (F.dy j : ℝ) * s.fx j := by
    exact_mod_cast h.member j
  simp only [innerMoment, zero_mul, add_zero, abs_neg, one_mul] at h0 h1
  push_cast at h1
  rw [← hm, neg_add_cancel_left] at h1
  exact ⟨h0, h1⟩

/-- **A member that passes the strength check takes at most its dissipation.** -/
theorem work_le_dissipation {s : State n m} {c : Capacity m} (h : F.Equilibrium s)
    (hc : F.StrengthOK s c) (j : Fin m) : F.memberWork v s j ≤ F.dissipation v c j := by
  obtain ⟨⟨-, ha, -, hb, -⟩, -⟩ := hc j
  obtain ⟨e1, e2⟩ := F.ends_le h hc j
  rw [← abs_neg] at e1 e2
  exact work_le_diamond (by exact_mod_cast ha) (by exact_mod_cast hb) e1 e2

/-- **Static theorem of plasticity for plane frames**: if a state in equilibrium passes the
strength check, then for every motion of the nodes the loads and reactions do at most the work
the members can dissipate. So no mechanism of the rigid, perfectly plastic frame (hinges at the
ends of members, axial yielding, linear interaction) collapses under these loads. -/
theorem static {s : State n m} {c : Capacity m} (h : F.Equilibrium s) (hc : F.StrengthOK s c) :
    loadWork v s ≤ ∑ j, F.dissipation v c j := by
  rw [F.virtual_work v h fun j => (hc j).1.1]
  exact sum_le_sum fun j _ => F.work_le_dissipation v h hc j

/-- **Static theorem for a damaged frame**: if the members marked `removed` carry no force,
the loads and reactions do at most the work the other members can dissipate. So the frame
without them (a column lost in an accident) does not collapse under these loads. -/
theorem static_without {s : State n m} {c : Capacity m} (h : F.Equilibrium s)
    (hc : F.StrengthOK s c) (removed : Fin m → Bool)
    (h0 : ∀ j, removed j = true → s.fx j = 0 ∧ s.fy j = 0 ∧ s.ms j = 0 ∧ s.me j = 0) :
    loadWork v s ≤ ∑ j, if removed j then 0 else F.dissipation v c j := by
  rw [F.virtual_work v h fun j => (hc j).1.1]
  refine sum_le_sum fun j _ => ?_
  cases hr : removed j
  · simpa using F.work_le_dissipation v h hc j
  · obtain ⟨a, b, c', d⟩ := h0 j hr
    simp [memberWork, axial, a, b, c', d]

/-- **A convex yield set through `(±P, 0)` and `(0, ±M)` contains the linear interaction**
`|N| / P + |a| / M ≤ 1`. So the linear interaction is on the safe side of every convex section
yield set with the same axial and bending strengths. -/
theorem mem_of_diamond {Y : Set (ℝ × ℝ)} (hY : Convex ℝ Y) {P M : ℝ} (hP : 0 < P) (hM : 0 < M)
    (h1 : (P, 0) ∈ Y) (h2 : (-P, 0) ∈ Y) (h3 : (0, M) ∈ Y) (h4 : (0, -M) ∈ Y) {N a : ℝ}
    (h : |N| / P + |a| / M ≤ 1) : (N, a) ∈ Y := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Y := by
    have := hY h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa using this
  set A := |N| / P
  set B := |a| / M
  have hA : 0 ≤ A := div_nonneg (abs_nonneg _) hP.le
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) hM.le
  have hX : ∃ X ∈ Y, A • X = (N, 0) := by
    rcases le_or_gt 0 N with hn | hn
    · refine ⟨(P, 0), h1, ?_⟩
      simp [A, abs_of_nonneg hn, div_mul_cancel₀ _ hP.ne']
    · refine ⟨(-P, 0), h2, ?_⟩
      simp [A, abs_of_neg hn, div_mul_cancel₀ _ hP.ne']
  have hZ : ∃ Z ∈ Y, B • Z = (0, a) := by
    rcases le_or_gt 0 a with hn | hn
    · refine ⟨(0, M), h3, ?_⟩
      simp [B, abs_of_nonneg hn, div_mul_cancel₀ _ hM.ne']
    · refine ⟨(0, -M), h4, ?_⟩
      simp [B, abs_of_neg hn, div_mul_cancel₀ _ hM.ne']
  obtain ⟨X, hXY, hXe⟩ := hX
  obtain ⟨Z, hZY, hZe⟩ := hZ
  have key := hY.sum_mem (t := (univ : Finset (Fin 3))) (w := ![A, B, 1 - A - B])
    (z := ![X, Z, (0, 0)]) (fun i _ => by fin_cases i <;> simp [hA, hB]; linarith)
    (by simp [Fin.sum_univ_three]) (fun i _ => by fin_cases i <;> simp [hXY, hZY, h0])
  simpa [Fin.sum_univ_three, hXe, hZe] using key

/-- **Static theorem with any convex yield sets**: let `Y j` be the yield set of member `j` in
(axial tension, moment), convex and through `(±axial, 0)` and `(0, ±bending)`, and `D j` any
bound of the work member `j` takes from forces with both ends in `Y j`. If a state in
equilibrium passes the strength check, the loads and reactions do at most `∑ D j` on every
motion. -/
theorem static_of_yield {s : State n m} {c : Capacity m} (h : F.Equilibrium s)
    (hc : F.StrengthOK s c) (Y : Fin m → Set (ℝ × ℝ)) (hY : ∀ j, Convex ℝ (Y j))
    (hYp : ∀ j, ((c.axial j : ℝ), 0) ∈ Y j ∧ (-(c.axial j : ℝ), 0) ∈ Y j ∧
      (0, (c.bending j : ℝ)) ∈ Y j ∧ (0, -(c.bending j : ℝ)) ∈ Y j)
    (D : Fin m → ℝ)
    (hD : ∀ j N a b, (N, a) ∈ Y j → (N, b) ∈ Y j →
      N * F.elong v j + a * F.hingeS v j + b * F.hingeE v j ≤ D j) :
    loadWork v s ≤ ∑ j, D j := by
  rw [F.virtual_work v h fun j => (hc j).1.1]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨⟨-, ha, -, hb, -⟩, -⟩ := hc j
  obtain ⟨e1, e2⟩ := F.ends_le h hc j
  rw [← abs_neg] at e1 e2
  obtain ⟨y1, y2, y3, y4⟩ := hYp j
  have ha' : (0 : ℝ) < c.axial j := by exact_mod_cast ha
  have hb' : (0 : ℝ) < c.bending j := by exact_mod_cast hb
  have := hD j _ _ _ (mem_of_diamond (hY j) ha' hb' y1 y2 y3 y4 e1)
    (mem_of_diamond (hY j) ha' hb' y1 y2 y3 y4 e2)
  simpa [memberWork] using this

/-- **The dissipation is never negative** when the strengths are not. -/
theorem dissipation_nonneg {c : Capacity m} (j : Fin m) (ha : 0 ≤ c.axial j) :
    0 ≤ F.dissipation v c j :=
  le_max_of_le_left (mul_nonneg (by exact_mod_cast ha) (abs_nonneg _))

/-- The dissipation depends on the capacity only through the axial and bending strengths. -/
theorem dissipation_congr {c c' : Capacity m} (ha : c.axial = c'.axial)
    (hb : c.bending = c'.bending) (j : Fin m) : F.dissipation v c j = F.dissipation v c' j := by
  simp only [dissipation, ha, hb]

section Rational

variable (q : Fin n → Fin 3 → ℚ)

/-- The motion with the rational velocities `q i = (u, w, θ)`. -/
def ofQ : Motion n := ⟨fun i => q i 0, fun i => q i 1, fun i => q i 2⟩

/-- The checker's `stretchQ` is `stretch`. -/
theorem stretchQ_eq (j : Fin m) : ((F.stretchQ q j : ℚ) : ℝ) = F.stretch (ofQ q) j := by
  simp only [stretchQ, stretch, ofQ]; push_cast; ring

/-- The checker's `chordQ` is `chord`. -/
theorem chordQ_eq (j : Fin m) : ((F.chordQ q j : ℚ) : ℝ) = F.chord (ofQ q) j := by
  simp only [chordQ, chord, ofQ]; push_cast; ring

/-- The checker's `hingeSQ` is `hingeS`. -/
theorem hingeSQ_eq (j : Fin m) : ((F.hingeSQ q j : ℚ) : ℝ) = F.hingeS (ofQ q) j := by
  simp only [hingeSQ, hingeS, Rat.cast_sub, chordQ_eq]; rfl

/-- The checker's `hingeEQ` is `hingeE`. -/
theorem hingeEQ_eq (j : Fin m) : ((F.hingeEQ q j : ℚ) : ℝ) = F.hingeE (ofQ q) j := by
  simp only [hingeEQ, hingeE, Rat.cast_sub, chordQ_eq]; rfl

/-- The checker's `workQ` is the work of the loads on the motion. -/
theorem workQ_eq (p : Fin n → Fin 3 → ℚ) :
    ((workQ q p : ℚ) : ℝ) = ∑ i, ((p i 0 : ℝ) * (ofQ q).u i + (p i 1 : ℝ) * (ofQ q).w i +
      (p i 2 : ℝ) * (ofQ q).θ i) := by
  simp only [workQ, List.sum_ofFn, Rat.cast_sum, Fin.sum_univ_three, ofQ]
  push_cast; rfl

/-- **The checker's bound of the dissipation is above it**, given `U ≥ √(lenSq j)`. -/
theorem dissipation_le_dissUpQ (c : Capacity m) {U : ℚ} {j : Fin m} (hl : 0 < F.lenSq j)
    (hU : F.lenSq j ≤ U ^ 2) (hU0 : 0 ≤ U) (ha : 0 ≤ c.axial j) :
    F.dissipation (ofQ q) c j ≤ F.dissUpQ q c U j := by
  have hl' : (0 : ℝ) < F.lenSq j := by exact_mod_cast hl
  have hsq : 0 < √(F.lenSq j : ℝ) := Real.sqrt_pos.mpr hl'
  have hsU : √(F.lenSq j : ℝ) ≤ U := by
    rw [Real.sqrt_le_left (by exact_mod_cast hU0)]; exact_mod_cast hU
  have hr : √(F.lenSq j : ℝ) * √(F.lenSq j : ℝ) = F.lenSq j := Real.mul_self_sqrt hl'.le
  simp only [dissipation, dissUpQ, Rat.abs_eq_abs, Rat.cast_max, Rat.cast_mul, Rat.cast_div,
    Rat.cast_add, Rat.cast_abs, stretchQ_eq, hingeSQ_eq, hingeEQ_eq, elong]
  refine max_le_max ?_ le_rfl
  rw [abs_div, abs_of_pos hsq, mul_div_assoc', div_le_div_iff₀ hsq hl']
  have ha' : (0 : ℝ) ≤ c.axial j := by exact_mod_cast ha
  set k := (c.axial j : ℝ) * |F.stretch (ofQ q) j|
  have hk : 0 ≤ k := mul_nonneg ha' (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left hsU (mul_nonneg hk hsq.le)
  have e : k * (F.lenSq j : ℝ) = k * √(F.lenSq j : ℝ) * √(F.lenSq j : ℝ) := by
    rw [mul_assoc k, hr]
  linarith

end Rational

end Frame

end Englib
