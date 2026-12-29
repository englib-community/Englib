/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.PrintProgram
public import Englib.Manufacturing.Print
public import Englib.Manufacturing.Print.Rest
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 3D printing program certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPrintProgram.safe`: every move of the program is allowed by the printer, and every
  move that extrudes has a volumetric flow of at most the limit.
-/

@[expose] public section

open Englib.Manufacturing.Print

namespace Englib.Cert

/-- **Every move of the program is allowed by the printer; every move that pushes plastic out of
the nozzle has a flow within the limit.** The moves are those that `Print.parse` reads from the
program (`V.parsed`). For each move: the nozzle is in the build volume at every place of the
straight line, the feed is within the limit, the nozzle has been waited for at a temperature at
which the firmware lets the filament move, and what is pulled back is not too long. A move of
length `ℓ` (in micrometres; its square is `m.len2`) that pushes `dNet` millionths of a millimetre
of filament out of the nozzle (what it pushes beyond the filament that was pulled back; the
filament has diameter `d`) at the feed `f` (micrometres per minute) has the volumetric flow
`dNet · (π d² / 4) · f / (6·10⁷ · ℓ)` in cubic millimetres per second: its square is at most `q²`,
`q` being the limit. The filament alone, without a length, goes at a feed `f` with
`(π d² / 4) · f ≤ 6·10⁴ · q`. All temperatures asked are within the limits. If the certificate
gives the bead and the head: the plastic of each move that extrudes fits in a bead of the stated
width and height along its path (the square of `dNet · area` is at most the square of
`1000 · w · h` times `m.len2`, with `area` at least the section of the filament in square
micrometres), and for each move the head is clear of the material of the beads of the moves before
it (`PMove.HeadClear`). If it also gives what the lines rest on: each line that goes sideways and
pushes plastic out has its bottom at the bed, or each point of it within the overhang of a line
of an earlier move whose top is within the tolerance of its bottom (`PMove.Rests`). -/
theorem VerifiedPrintProgram.safe (V : VerifiedPrintProgram) :
    (∀ m ∈ V.moves, m.Allowed V.M) ∧
    (∀ m ∈ V.moves, 0 < m.dNet → m.len2 ≠ 0 →
      ((m.dNet : ℝ) * (Real.pi * (V.d : ℝ) ^ 2 / 4) * m.feed) ^ 2 ≤
        (60000000 * (V.q : ℝ)) ^ 2 * m.len2) ∧
    (∀ m ∈ V.moves, 0 < m.dNet → m.len2 = 0 →
      (Real.pi * (V.d : ℝ) ^ 2 / 4) * m.feed ≤ 60000 * (V.q : ℝ)) ∧
    (∀ p, V.part = some p →
      (∀ m ∈ V.moves, m.extrudes = true →
        (m.dNet * p.1.area) * (m.dNet * p.1.area) ≤
          (1000 * p.1.w * p.1.h) * (1000 * p.1.w * p.1.h) * m.len2) ∧
      (Real.pi * (V.d : ℝ) ^ 2 / 4) * 1000000 ≤ p.1.area ∧
      ∀ j (hj : j < V.moves.size),
        (V.moves[j]).HeadClear p.2 (beadPrisms p.1 V.moves) j) ∧
    (∀ r p, V.rest = some r → V.part = some p →
      ∀ k (hk : k < V.moves.size), (V.moves[k]).Rests p.1 r V.moves k) ∧
    ∀ t ∈ V.heats, 0 ≤ t.value ∧ t.value ≤ (if t.bed then V.M.maxBed else V.M.maxHotend) := by
  obtain ⟨hmoves, hheats⟩ := checkPrint_sound V.ok
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hd : (0 : ℝ) ≤ (V.d : ℝ) ^ 2 := sq_nonneg _
  have hAA : Real.pi * (V.d : ℝ) ^ 2 / 4 ≤ 63 / 20 * (V.d : ℝ) * V.d / 4 := by
    nlinarith [hpi, hd]
  have hA0 : 0 ≤ Real.pi * (V.d : ℝ) ^ 2 / 4 := by positivity
  have hAhi : 0 ≤ 63 / 20 * (V.d : ℝ) * V.d / 4 := by nlinarith [hd]
  have hFA : (V.M.flowF : ℝ) * (63 / 20 * (V.d : ℝ) * V.d / 4) ≤ 60000000 * (V.q : ℝ) := by
    have h : ((V.M.flowF : ℚ) * (63 / 20 * V.d * V.d / 4) : ℚ) ≤ 60000000 * V.q := V.flowF
    have h2 : (((V.M.flowF : ℚ) * (63 / 20 * V.d * V.d / 4) : ℚ) : ℝ) ≤
        ((60000000 * V.q : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    exact h2
  refine ⟨hmoves, fun m hm hpos hlen => ?_, fun m hm hpos hlen => ?_, fun p hp => ?_,
    fun r p hr hp => checkRest_sound (V.restOk r p hr hp), hheats⟩
  · obtain ⟨-, -, -, -, hx, -⟩ := hmoves m hm
    exact flow_sq hA0 hAA V.flowNonneg hFA m.len2_nonneg ((hx hpos).2 hlen)
  · obtain ⟨-, hf0, -, -, hx, -⟩ := hmoves m hm
    have := flow_alone hAA hf0 hFA hAhi ((hx hpos).1 hlen)
    linarith
  · obtain ⟨hr, ha, hc⟩ := V.partOk p hp
    obtain ⟨hfit, hhead⟩ := checkPart_sound hr hc
    refine ⟨hfit, ?_, hhead⟩
    have ha' : ((63 / 20 * V.d * V.d / 4 * 1000000 : ℚ) : ℝ) ≤ ((p.1.area : ℚ) : ℝ) := by
      exact_mod_cast ha
    push_cast at ha'
    nlinarith [hpi, hd]

end Englib.Cert
