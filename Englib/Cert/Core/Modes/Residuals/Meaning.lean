/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Modes.Residuals
public import Englib.Core.Modes.Residual

/-!
# What a verified `mode-residuals` certificate means

With `K` the symmetric stiffness of the entries (`CentralDiff.stiff`) and `M` the diagonal
matrix of the lumped masses, the structure has a full set of modes, and for each claim
`[lo, hi]` every full set has a mode whose frequency `√λ / 2π` lies in `[lo, hi]`
(`VerifiedModeResiduals.near`). The claims do not say which mode (its number), and two claims
may be met by the same mode when their ranges overlap.
-/

@[expose] public section

namespace Englib.Cert

open Englib.CentralDiff Englib.ModeCount Englib.ModeResidual

namespace VerifiedModeResiduals

variable (V : VerifiedModeResiduals)

/-- **The model has a full set of modes.** -/
theorem basis : Nonempty (ModeBasis (stiff (n := V.mass.size) V.entries) (lumped (massR V.mass)))
    := by
  have hm := V.model
  simp only [modelOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    at hm
  exact exists_basis_lumped (stiff_symm V.entries) fun i => by
    simp only [massR]; exact_mod_cast hm.2 i.val i.isLt

/-- **Each claimed range holds a natural frequency**, in every full set of modes. -/
theorem near (B : ModeBasis (stiff (n := V.mass.size) V.entries) (lumped (massR V.mass)))
    : ∀ c ∈ V.modes, ∃ i, ((c.val.2.2.1 : ℚ) : ℝ) ≤ Real.sqrt (B.lam i) / (2 * Real.pi) ∧
      Real.sqrt (B.lam i) / (2 * Real.pi) ≤ ((c.val.2.2.2 : ℚ) : ℝ) :=
  fun c _ => nearOk_sound V.model c.property.2 B

end VerifiedModeResiduals

end Englib.Cert
