/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetFloat
public import Englib.Core.NeuralNet.Rounded

/-!
# Bounds on a ReLU network run in floating point: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReluFloat.mem`.
* `Cert.rounds_fmtOfName`, `Cert.rounds_fmtOfName_flush`: the models the checker uses for a
  binary format hold for rounding to nearest, without or with flushing to zero;
  `Cert.rounds_fmtOfName_e4m3_flush`: the same for `E4M3` with flushing.
-/

@[expose] public section

open Englib.NeuralNet
open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every input in the box gives, in floating point, outputs within the claimed bounds**:
for every output `y` the network may give when run with the certificate's precisions (`EvalF`:
products rounded to nearest in their format or exact, sums in any order and grouping, with or
without fused multiply-add, outputs rounded or not). -/
theorem VerifiedReluFloat.mem (V : VerifiedReluFloat) {x y : List ℚ} (hx : InBox V.I.l V.I.u x)
    (hy : EvalF V.P V.I.net x y) : InBox V.I.A V.I.B y :=
  evalF_mem_of_cells V.P V.I.net V.ok.1 V.ok.2.1 V.ok.2.2 hx hy

/-- **The model of a binary format holds for rounding to nearest**, ties to even: for a format
of `Float.Binary.ofName` (`binary16`, `binary32`, `binary64`, `bfloat16`, `e5m2`, ...), the
model `fmtOfName false s` the checker uses holds for `roundRaw` (`Float.rounds_roundRaw`). -/
theorem rounds_fmtOfName {s : String} {B : Float.Binary} (hs : Float.Binary.ofName s = some B)
    (hp : 1 ≤ B.p) (x : ℚ) :
    ∃ F, fmtOfName false s = some F ∧ Float.Rounds F x (B.roundRaw x) := by
  have he : (s == "e4m3") = false := by
    rcases h : s == "e4m3"
    · rfl
    · rw [beq_iff_eq.mp h] at hs; simp [Float.Binary.ofName] at hs
  refine ⟨B.fmt, by simp [fmtOfName, he, hs], ?_⟩
  obtain ⟨p, emax⟩ := B
  exact Float.rounds_roundRaw hp x

/-- **The model with flushing holds for hardware that flushes subnormal results to zero**: for
a format of `Float.Binary.ofName`, a result rounded to nearest, ties to even, or replaced by `0`
when it or the exact result is below the least positive normal number in magnitude, satisfies
the model `fmtOfName true s` the checker uses with `"subnormals": "flush"`
(`Float.rounds_flush`). -/
theorem rounds_fmtOfName_flush {s : String} {B : Float.Binary}
    (hs : Float.Binary.ofName s = some B) (hp : 1 ≤ B.p) {x y : ℚ}
    (h : y = B.roundRaw x ∨ y = 0 ∧ (|x| < B.minNormal ∨ |B.roundRaw x| < B.minNormal)) :
    ∃ F, fmtOfName true s = some F ∧ Float.Rounds F x y := by
  have he : (s == "e4m3") = false := by
    rcases h : s == "e4m3"
    · rfl
    · rw [beq_iff_eq.mp h] at hs; simp [Float.Binary.ofName] at hs
  refine ⟨(B.fmt.withDir .tiesToEven).flush B.minNormal, by simp [fmtOfName, he, hs,
    Float.Fmt.withDir], Float.rounds_flush B hp .tiesToEven ?_⟩
  simpa [Float.Binary.roundDirRaw_tiesToEven] using h

/-- **The model of `E4M3` with flushing holds for hardware that flushes subnormal results to
zero**: a result rounded to nearest, ties to even, on the grid of `E4M3`, or replaced by `0`
when it or the exact result is below `2^(−6)`, the least positive normal number of `E4M3`, in
magnitude, satisfies the model `fmtOfName true "e4m3"` the checker uses (`Float.rounds_flush`;
the model says nothing above 448, `Float.Fmt.e4m3`). -/
theorem rounds_fmtOfName_e4m3_flush {x y : ℚ}
    (h : y = Float.Binary.e4m3Grid.roundRaw x ∨ y = 0 ∧
      (|x| < Float.Binary.e4m3Grid.minNormal ∨
        |Float.Binary.e4m3Grid.roundRaw x| < Float.Binary.e4m3Grid.minNormal)) :
    ∃ F, fmtOfName true "e4m3" = some F ∧ Float.Rounds F x y := by
  refine ⟨Float.Fmt.e4m3.flush Float.Binary.e4m3Grid.minNormal, by simp [fmtOfName], ?_⟩
  intro _
  have r := Float.Binary.roundRaw_err Float.Binary.e4m3Grid (by decide) x
  have ht : (0 : ℚ) ≤ Float.Binary.e4m3Grid.minNormal := by
    simp only [Float.Binary.minNormal]; positivity
  have hu : (0 : ℚ) ≤ Float.Binary.e4m3Grid.u * |x| :=
    mul_nonneg (by simp only [Float.Binary.u]; positivity) (abs_nonneg x)
  simp only [Float.Fmt.flush, Float.Fmt.e4m3, Float.Binary.fmt, Float.Fmt.binary]
  simp only [Float.Binary.u, Float.Binary.eta] at r hu
  have he : (0 : ℚ) ≤ 1 / 2 ^ (Float.Binary.e4m3Grid.p + Float.Binary.e4m3Grid.emax - 1) := by
    positivity
  rcases h with rfl | ⟨rfl, hs | hs⟩
  · linarith
  · rw [zero_sub, abs_neg]; linarith
  · rw [zero_sub, abs_neg]
    have := abs_sub_abs_le_abs_sub x (Float.Binary.e4m3Grid.roundRaw x)
    rw [abs_sub_comm] at this
    linarith

end Englib.Cert
