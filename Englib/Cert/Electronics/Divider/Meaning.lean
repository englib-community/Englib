/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Divider
public import Englib.Electronics.Divider
public import Englib.Electronics.ESeries

/-!
# Divider certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDivider.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **For any resistances in their ranges, the output is in the window.** -/
theorem VerifiedDivider.within (V : VerifiedDivider) {R₁ R₂ : ℚ} (h₁ : V.a₁ ≤ R₁) (h₁' : R₁ ≤ V.b₁)
    (h₂ : V.a₂ ≤ R₂) (h₂' : R₂ ≤ V.b₂) :
    V.lo ≤ Divider.out V.Vs R₁ R₂ ∧ Divider.out V.Vs R₁ R₂ ≤ V.hi := by
  obtain ⟨l, u⟩ := Divider.out_bounds V.ok.1 V.ok.2.1 h₁ h₁' V.ok.2.2.1 h₂ h₂'
  exact ⟨V.ok.2.2.2.1.trans l, u.trans V.ok.2.2.2.2⟩

end Englib.Cert
