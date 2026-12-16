/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.AlohaThroughput
public import Englib.Core.Elementary.Exp
public import Englib.Communications.Aloha

/-!
# ALOHA throughput certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAlohaThroughput.throughput_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The channel carries at least the throughput claimed**, which is at most `1 / (2e)`. -/
theorem VerifiedAlohaThroughput.throughput_ge (V : VerifiedAlohaThroughput) :
    (V.S : ℝ) ≤ Aloha.throughput V.G ∧ (V.S : ℝ) ≤ 1 / (2 * Real.exp 1) := by
  have h_V_ok := V.ok
  simp only [AlohaThroughputCheck, Englib.ExpBounds.expLoQ_eq] at h_V_ok
  obtain ⟨hG, hS⟩ := h_V_ok
  have e := ExpBounds.expLo_le (-(2 * V.G))
  push_cast at e
  have hG' : (0 : ℝ) ≤ V.G := by exact_mod_cast hG
  have h2 : ((V.S : ℚ) : ℝ) ≤ ((V.G * ExpBounds.expLo (-(2 * V.G)) : ℚ) : ℝ) := by
    exact_mod_cast hS
  push_cast at h2
  have h3 : (V.S : ℝ) ≤ Aloha.throughput V.G := by
    unfold Aloha.throughput
    exact h2.trans (mul_le_mul_of_nonneg_left e hG')
  exact ⟨h3, h3.trans (Aloha.throughput_le _)⟩

end Englib.Cert
