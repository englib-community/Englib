/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetQuantized
public import Englib.Core.NeuralNet.Quantized

/-!
# Bounds on a quantised network: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedQuantNet.mem`, `Cert.VerifiedQuantNet.acc`.
-/

@[expose] public section

open Englib.NeuralNet
open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every input in the box gives outputs within the claimed bounds**: the quantised network,
run in integer arithmetic with the certificate's rounding (`qEval`), maps every input of the box
into the claimed box. -/
theorem VerifiedQuantNet.mem (V : VerifiedQuantNet) {x : List ℚ} (hx : InBox V.l V.u x) :
    InBox V.A V.B (qEval V.R V.net x) :=
  qEval_mem_of_cells V.R _ V.net V.ok.1 V.ok.2.1 V.ok.2.2 hx

/-- **No accumulator overflows** in the first layer: for every input in the box, the bias and
the terms of each row's accumulator have absolute values summing to at most
`2^(bits − 1) − 1`, so every partial sum, in any order, fits a `bits`-bit integer. (The later
layers are checked the same way on the propagated boxes: `qBounds`.) -/
theorem VerifiedQuantNet.acc (V : VerifiedQuantNet) {L : QLayer} {Ls : List QLayer}
    (hnet : V.net = L :: Ls) {x : List ℚ} (hx : InBox V.l V.u x) {w : List ℚ} {b m : ℚ}
    (hr : ((w, b), m) ∈ (L.W.zip L.b).zip L.m) :
    |b| + ((List.zipWith (· * ·) w (shift L.zx x)).map abs).sum ≤ 2 ^ (V.bits - 1) - 1 := by
  obtain ⟨c, hc, hcx⟩ := exists_cell V.ok.1 V.ok.2.1 hx
  have hok := (V.ok.2.2 c hc).1
  rw [hnet] at hok
  simp only [qBounds, Bool.and_eq_true, qLayerOk, beq_iff_eq, List.all_eq_true] at hok
  have := hok.1.2 _ hr
  simp only [qRowOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact (acc_le L.zx w b hcx).trans this.2

end Englib.Cert
