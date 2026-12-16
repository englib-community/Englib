/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Machine.Bolts
public import Englib.Mechanical.Machine.Fasteners

/-!
# Bolt certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBolts.holds`.
-/

@[expose] public section

open Englib.Cert

namespace Englib.Cert

/-- **The load is at most `n π/4 (d − 0.9382 P)² Re / γ`**, with the thread and class taken from
the catalogs. -/
theorem VerifiedBolts.holds (V : VerifiedBolts) :
    (V.load : ℝ) ≤ V.count * (Real.pi / 4 *
      ((V.thread.d : ℝ) - Fasteners.stressPitchFactor * V.thread.pitch) ^ 2) * V.cls.yield /
      V.γ := by
  have h := Fasteners.stressAreaLo_le V.thread
  have hl : (V.load : ℝ) ≤ (Fasteners.tensionCapacity V.count V.thread V.cls V.γ : ℚ) := by
    exact_mod_cast V.ok
  have hy : (0 : ℝ) ≤ V.cls.yield := by
    have := V.classIn
    simp only [Fasteners.classes, List.mem_map] at this
    obtain ⟨⟨a, b⟩, _, e⟩ := this
    simp only [Prod.mk.injEq] at e
    rw [← e.2]
    push_cast
    positivity
  have hγ : (0 : ℝ) < V.γ := by exact_mod_cast V.γpos
  refine hl.trans ?_
  simp only [Fasteners.tensionCapacity]
  push_cast
  apply div_le_div_of_nonneg_right _ hγ.le
  apply mul_le_mul_of_nonneg_right _ hy
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Englib.Cert
