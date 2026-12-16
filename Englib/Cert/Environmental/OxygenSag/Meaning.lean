/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.OxygenSag
public import Englib.Core.Elementary.Exp
public import Englib.Environmental.River

/-!
# River oxygen sag certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedOxygenSag.deficit_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The deficit at the time given is at most the claim.** -/
theorem VerifiedOxygenSag.deficit_le (V : VerifiedOxygenSag) :
    River.deficit V.k V.r V.L V.D0 V.t ≤ V.Dmax := by
  have h_V_ok := V.ok
  simp only [OxygenSagCheck, Englib.ExpBounds.expHiQ_eq, Englib.ExpBounds.expLoQ_eq] at h_V_ok
  obtain ⟨hk, hkr, hL, hD, -, h⟩ := h_V_ok
  have hk' : (0 : ℝ) ≤ V.k := by exact_mod_cast hk
  have hkr' : (V.k : ℝ) < V.r := by exact_mod_cast hkr
  have hL' : (0 : ℝ) ≤ V.L := by exact_mod_cast hL
  have hD' : (0 : ℝ) ≤ V.D0 := by exact_mod_cast hD
  have e1 := ExpBounds.le_expHi (-(V.k * V.t))
  have e2 := ExpBounds.expLo_le (-(V.r * V.t))
  have e3 := ExpBounds.le_expHi (-(V.r * V.t))
  have h' : ((V.k * V.L / (V.r - V.k) * (ExpBounds.expHi (-(V.k * V.t)) -
      ExpBounds.expLo (-(V.r * V.t))) + V.D0 * ExpBounds.expHi (-(V.r * V.t)) : ℚ) : ℝ) ≤
      (V.Dmax : ℝ) := by exact_mod_cast h
  push_cast at e1 e2 e3 h'
  have hA : (0 : ℝ) ≤ V.k * V.L / (V.r - V.k) :=
    div_nonneg (mul_nonneg hk' hL') (by linarith)
  unfold River.deficit
  refine le_trans ?_ h'
  gcongr

end Englib.Cert
