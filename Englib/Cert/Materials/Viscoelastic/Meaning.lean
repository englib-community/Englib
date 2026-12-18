/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.Viscoelastic
public import Englib.Core.Elementary.Exp
public import Englib.Materials.Viscoelastic

/-!
# Creep certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCreep.creep_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The strain stays at most the one claimed** at every time `s ≤ t` (Kelvin–Voigt model). -/
theorem VerifiedCreep.creep_le (C : VerifiedCreep) {s : ℝ} (hs : s ≤ C.t) :
    Viscoelastic.creep C.σ C.E C.τ s ≤ C.εmax := by
  obtain ⟨hσ, hE, hτ⟩ := C.hdata
  have k : (0 : ℝ) ≤ (C.σ : ℝ) / C.E := by
    have : (0 : ℚ) ≤ C.σ / C.E := div_nonneg hσ hE.le
    exact_mod_cast this
  have hτ' : (0 : ℝ) < C.τ := by exact_mod_cast hτ
  have m := Viscoelastic.creep_mono k hτ' hs
  have e := ExpBounds.expLo_le (-(C.t / C.τ))
  have b : ((creepHi C.σ C.E C.τ C.t : ℚ) : ℝ) ≤ C.εmax := by exact_mod_cast C.ok
  simp only [creepHi, ExpBounds.expLoQ_eq] at b
  push_cast at b e
  refine m.trans (le_trans ?_ b)
  unfold Viscoelastic.creep
  exact mul_le_mul_of_nonneg_left (by linarith) k

end Englib.Cert
