/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.Ceramics
public import Englib.Core.Elementary.Exp
public import Englib.Materials.Ceramics

/-!
# Brittle part survival certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWeibull.survive_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The part holds with at least the chance claimed**, and so does any part of the same
material with a smaller volume `W ≤ V` under a lower stress `t ≤ σ` (Weibull's law). -/
theorem VerifiedWeibull.survive_ge (C : VerifiedWeibull) {W t : ℚ} (hW : 0 ≤ W) (hWV : W ≤ C.V)
    (ht : 0 ≤ t) (htσ : t ≤ C.σ) :
    (C.P : ℝ) ≤ Ceramics.survive (1 / C.V₀) C.m W (t / C.σ₀) := by
  obtain ⟨h0, hs0, -, -⟩ := C.hdata
  have e := ExpBounds.expLo_le (-weibullRisk C.V₀ C.σ₀ C.m C.V C.σ)
  have p : (C.P : ℝ) ≤ (ExpBounds.expLo (-weibullRisk C.V₀ C.σ₀ C.m C.V C.σ) : ℚ) := by
    have h := C.ok
    rw [weibullLo, ExpBounds.expLoQ_eq] at h
    exact_mod_cast h
  have a : (C.P : ℝ) ≤ Ceramics.survive (1 / C.V₀) C.m C.V (C.σ / C.σ₀) := by
    refine p.trans (le_of_le_of_eq e ?_)
    simp only [weibullRisk, Ceramics.survive]
    push_cast
    ring_nf
  refine a.trans (Ceramics.survive_anti C.m (by positivity) (by exact_mod_cast hW)
    (by exact_mod_cast hWV) (by positivity) ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast htσ) (by exact_mod_cast hs0.le)

end Englib.Cert
