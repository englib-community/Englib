/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.Fluid.Venturi
public import Englib.Core.Elementary.Sqrt
public import Englib.FluidThermal.Fluid.Venturi

/-!
# Flowmeter certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedVenturi.flow_mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The flow lies between `minFlow` and `maxFlow`.** -/
theorem VerifiedVenturi.flow_mem (V : VerifiedVenturi) :
    (V.lo : ℝ) ≤ Venturi.flow V.Cd V.A V.β V.ρ V.Δp ∧
      Venturi.flow V.Cd V.A V.β V.ρ V.Δp ≤ V.hi := by
  obtain ⟨hc, -, -, b, h1, h2⟩ := V.ok
  have l := SqrtBounds.lo_le b
  have u := SqrtBounds.le_hi b
  have hc' : (0 : ℝ) ≤ (V.Cd : ℝ) * V.A := by exact_mod_cast hc
  have e : Venturi.flow V.Cd V.A V.β V.ρ V.Δp =
      (V.Cd : ℝ) * V.A * √((venturiSq V.β V.ρ V.Δp : ℚ) : ℝ) := by
    simp only [Venturi.flow, venturiSq]; push_cast; ring_nf
  have h1' : (V.lo : ℝ) ≤ (V.Cd : ℝ) * V.A * (SqrtBounds.lo (venturiSq V.β V.ρ V.Δp) : ℚ) := by
    exact_mod_cast h1
  have h2' : (V.Cd : ℝ) * V.A * (SqrtBounds.hi (venturiSq V.β V.ρ V.Δp) : ℚ) ≤ V.hi := by
    exact_mod_cast h2
  rw [e]
  exact ⟨h1'.trans (mul_le_mul_of_nonneg_left l hc'),
    (mul_le_mul_of_nonneg_left u hc').trans h2'⟩

end Englib.Cert
